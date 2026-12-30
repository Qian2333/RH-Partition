// Reduced gap overview, direct neighborhoods and module browser for the proof DAG.
function createDagLens() {
  const host = $("dagLens");
  const colors = {closed:"accent", blocked:"blocked", uncertain:"muted", F:"red", T:"amber", E:"violet", U:"pending"};
  const label = key => ({
    closed:tr("已闭合","Closed"), blocked:tr("依赖受阻","Blocked"), uncertain:tr("依赖待定","Uncertain")
  })[key] || statusNames[key];
  const family = t => t.mods.at(-1).split(".").slice(0,2).join(".");
  const report = () => analysis.models[$("graphModel").value];
  const status = id => report().status.get(id);
  const shade = id => `var(--${colors[status(id)]})`;
  const groups = new Map();
  const moduleBody = $("dagModules");
  let links = [];

  function nodeButton(id, center=false) {
    const t = byID.get(id);
    const gain = report().gain.get(id);
    const extra = gain == null ? "" : ` <b class="num">+${num(gain)}</b>`;
    const hint = `${id} · ${layerName(t.layer)} · ${primaryTitle(t)} · ${label(status(id))}` +
      (gain == null ? "" : tr(` · 补齐新增闭合 ${gain} 题`,` · ${gain} additional tasks closed if repaired`));
    return `<button class="dag-item" style="--dag-color:${shade(id)}" data-point="${esc(id)}"
      ${center ? `data-id="${esc(id)}"` : `data-jump="${esc(id)}"`}
      title="${esc(hint)}" aria-label="${esc(hint)}">
      <span class="num">${esc(id)}</span>
      <span class="dag-name">${esc(family(t))}</span>
      <span class="dag-result">${esc(label(status(id)))}${extra}</span>
    </button>`;
  }

  // Use the actual button boxes so labels, font metrics, and the mobile layout
  // can change without turning the diagram into a shrunken desktop SVG.
  function wires() {
    const frame = $("dagFlow");
    if (!frame || !frame.clientWidth) return;
    const svg = frame.querySelector("svg");
    const origin = svg.getBoundingClientRect();
    const vertical = getComputedStyle(frame).flexDirection === "column";
    const boxes = new Map(Array.from(frame.querySelectorAll("[data-point]"),
      b => [b.dataset.point, b.getBoundingClientRect()]));
    const curves = links.map(([a,b]) => {
      const u = boxes.get(a), v = boxes.get(b);
      const x1 = u.right - origin.x - (vertical ? u.width/2 : 0);
      const y1 = u.bottom - origin.y - (vertical ? 0 : u.height/2);
      const x2 = v.left - origin.x + (vertical ? v.width/2 : -3);
      const y2 = v.top - origin.y + (vertical ? -3 : v.height/2);
      const dx = vertical ? 0 : (x2-x1)*.52, dy = vertical ? (y2-y1)*.52 : 0;
      return `<path d="M${x1} ${y1} C${x1+dx} ${y1+dy},${x2-dx} ${y2-dy},${x2} ${y2}" marker-end="url(#dagArrow)"/>`;
    });
    svg.innerHTML = `<defs><marker id="dagArrow" markerWidth="6" markerHeight="6" refX="5" refY="3" orient="auto"><path d="M0 0L6 3L0 6Z" fill="var(--accent)"/></marker></defs>
      <g fill="none" stroke="var(--accent)" stroke-width="1.5" opacity=".8">${curves.join("")}</g>`;
  }
  const observer = new ResizeObserver(wires);
  function flow(stages, edges, center) {
    links = edges;
    const compact = stages.some(s => s.length > 2);
    return `<div id="dagFlow" class="${compact ? "dag-many" : ""}">
      <svg aria-hidden="true"></svg>${stages.map(stage =>
        `<div class="dag-stage">${stage.map(id => nodeButton(id, id === center)).join("")}</div>`).join("")}
    </div>`;
  }

  // Transitive reduction on the *selected tasks*. Grouping all tasks by
  // namespace before tracing edges would introduce spurious cycles.
  function summary(target) {
    const {bottlenecks} = report();
    const shown = bottlenecks.slice(0,5);
    const ids = [...new Set([...shown.map(b => b.id), target.id])];
    const rank = new Map(), edges = [];
    for (const id of [...ids].sort((a,b) => byID.get(b).layer - byID.get(a).layer)) {
      const next = ids.filter(v => analysis.down.get(id).has(v));
      rank.set(id, Math.max(0, ...next.map(v => 1+rank.get(v))));
      for (const v of next) {
        if (!next.some(w => analysis.up.get(v).has(w))) edges.push([id,v]);
      }
    }
    const stages = Array.from({length:Math.max(...rank.values())+1}, (_,i) =>
      ids.filter(id => rank.get(id)===i)).reverse();
    const count = `${num(shown.length)} / ${num(bottlenecks.length)}`;
    const desc = tr("按单题补齐后的新增闭合数排序，含该题。箭头省略中间步骤，不同缺口的下游可能重叠。",
      "Ranked by extra tasks closed if only that gap were filled, including the task itself. Arrows skip intermediate steps. Downstream sets may overlap.");
    return `<div class="between dag-heading"><strong>${tr("通往主定理的缺口","Gaps on the way to the theorem")}</strong>
      <small>${tr(`展示 ${count} 个失败或超时任务`,`Showing ${count} failed or timed-out tasks`)}</small></div>
      ${flow(stages, edges)}
      <p class="chartnote">${desc}</p>`;
  }

  function local(t, expanded=false) {
    const r = report();
    const up = analysis.up.get(t.id), dn = analysis.down.get(t.id);
    const missing = r.blockedBy(t.id);
    const affected = [...dn].filter(id => r.status.get(id)==="blocked").length;
    const hasGap = r.gain.has(t.id);
    const keys = [
      [tr("上游任务","Ancestors"), up.size],
      [tr("下游任务","Descendants"), dn.size],
      [tr("上游失败或超时","Upstream gaps"), missing.length],
      hasGap ? [tr("相关受阻题","Blocked descendants"), affected] :
        [tr("经过本题的最长链","Longest chain through task"), analysis.route(t.id).length]
    ];
    const prior = expanded ? t.up : t.up.slice(0,4), later = expanded ? t.dn : t.dn.slice(0,4);
    const before = prior.map(id => [id,t.id]), after = later.map(id => [t.id,id]);
    const more = t.up.length > 4 || t.dn.length > 4;
    const gapText = !hasGap ? "" : r.gain.get(t.id) ? tr(
      `仅补齐本题，预计新增闭合 ${r.gain.get(t.id)} 题（含本题）。受阻题可能还缺少其他前置证明。`,
      `Filling only this gap adds ${r.gain.get(t.id)} closed tasks, counting this task. Blocked tasks may depend on other gaps.`) :
      tr("还有前置任务未通过或待确认。仅补齐本题，闭合数不变。",
        "Some prerequisites are missing or unconfirmed. Filling this gap alone would not close any tasks.");
    const blockers = missing.length ? `<div class="row dag-gaps"><span>${tr("上游缺口","Upstream gaps")}</span>
      ${missing.slice(0,5).map(id => `<button class="num" data-jump="${esc(id)}">${esc(id)}</button>`).join("")}
      ${missing.length > 5 ? `<small>+${num(missing.length-5)}</small>` : ""}</div>` : "";
    return `<div class="between dag-heading"><strong>${esc(t.id)} · ${layerName(t.layer)}</strong>
        <small>${tr("直接依赖，点击相邻任务继续追踪","Direct dependencies · select a neighbor to follow it")}</small></div>
      ${flow([prior,[t.id],later].filter(s => s.length), [...before,...after], t.id)}
      ${more ? `<button class="btn" id="dagNeighbors" aria-expanded="${expanded}">${expanded ? tr("收起相邻任务","Show fewer neighbors") :
        tr(`展开全部 ${t.up.length} 个前置、${t.dn.length} 个后续任务`,`Show all neighbors · ${t.up.length} upstream, ${t.dn.length} downstream`)}</button>` : ""}
      <div class="dag-stats">${keys.map(([k,v])=>`<div><span>${esc(k)}</span><strong class="num">${num(v)}</strong></div>`).join("")}</div>
      ${blockers}${gapText ? `<p class="chartnote">${gapText}</p>` : ""}`;
  }

  function moduleSummary() {
    const list = [...groups].sort(([a],[b]) => a.localeCompare(b));
    const rows = list.map(([name,group]) => {
      const closed = group.filter(t => status(t.id)==="closed").length;
      return `<details class="dag-group" name="dag-module">
        <summary><span>${esc(name)}</span><span class="num">${closed}/${group.length}</span>${icon("down")}</summary>
        <div class="dag-group-items">${group.map(t => {
          const hint = `${t.id} · ${label(status(t.id))} · ${primaryTitle(t)}`;
          return `<button data-jump="${esc(t.id)}" title="${esc(hint)}" aria-label="${esc(hint)}"
            style="--dag-color:${shade(t.id)}"><i></i>${esc(t.id.split("_").at(-1))}</button>`;
        }).join("")}</div>
      </details>`;
    });
    return `<p class="chartnote">${tr("按每题主模块名称的前两段分组。数字为闭合题数 / 总题数，展开后点击题号查看直接依赖。",
      "Grouped by the first two components of each main module name. Counts show closed / total. Expand a group and choose a task to inspect its direct dependencies.")}</p>
      <div class="dag-groups">${rows.join("")}</div>`;
  }
  function render(view,t,target,expanded=false) {
    observer.disconnect();
    if (!groups.size) for (const task of tasks) {
      const key = family(task);
      if (!groups.has(key)) groups.set(key,[]);
      groups.get(key).push(task);
    }
    const isSummary = view==="summary";
    host.hidden = view==="full";
    host.innerHTML = isSummary ? summary(target) : view==="local" ? local(t,expanded) :
      view==="critical" ? `<p class="traceText">${tr(
        `${analysis.pathCount} 条并列最长链，每条含 ${analysis.longest} 道题。高亮共 ${analysis.critical.size} 个任务，按依赖步数计算，未使用运行时间。`,
        `${analysis.pathCount} longest chains of ${analysis.longest} tasks each. The ${analysis.critical.size} highlighted tasks are based on dependency depth, not run time.`)}</p>` : "";
    const frame = $("dagFlow");
    if (frame) observer.observe(frame);
    if ($("dagNeighbors")) $("dagNeighbors").onclick = () => {
      render(view,t,target,!expanded);
      $("dagNeighbors").focus({preventScroll:true});
      if (expanded) host.scrollIntoView({block:"nearest"});
    };
    moduleBody.hidden = !isSummary;
    if (isSummary) {
      const list = moduleBody.querySelector("div");
      moduleBody.querySelector("summary").innerHTML = `${icon("layers")} ${tr(`展开 ${groups.size} 个数学模块`,`Explore ${groups.size} module groups`)} ${icon("down")}`;
      moduleBody.ontoggle = () => { if (moduleBody.open) list.innerHTML = moduleSummary(); };
      list.innerHTML = moduleBody.open ? moduleSummary() : "";
    }
  }
  return {render,colors,label};
}

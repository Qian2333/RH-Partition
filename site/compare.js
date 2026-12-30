"use strict";

// Compare independent attempts on the same tasks. Keep E/U rows inspectable
// without treating them as negative evidence for a model's ability.
const renderCompare = (() => {
  const pageSize = 10;
  const symbols = {P:"✓", F:"×", T:"◷", E:"!", U:"–"};
  const state = {selected:null, tier:"", part:"", filter:"none", winner:"", page:0};

  function compare(subset, indices) {
    const groups = {all:[], none:[], solo:[], shared:[], full:[], excluded:[]};
    const passes = indices.map(() => 0);
    const exclusive = indices.map(() => 0);
    let infra = 0, pending = 0;
    for (const task of subset) {
      const codes = indices.map(i => record(models[i], task)[0]);
      const row = {task, codes};
      if (!codes.every(code => ["P","F","T"].includes(code))) {
        if (codes.includes("E")) infra++;
        if (codes.includes("U")) pending++;
        groups.excluded.push(row);
        continue;
      }
      groups.all.push(row);
      let count = 0;
      codes.forEach((code, j) => {
        if (code === "P") { passes[j]++; count++; }
      });
      if (count === 1) {
        const j = codes.indexOf("P");
        exclusive[j]++;
        row.winner = indices[j];
      }
      const key = count === 0 ? "none" : count === 1 ? "solo" : count === indices.length ? "full" : "shared";
      groups[key].push(row);
    }
    const best = Math.max(...passes);
    const union = groups.all.length - groups.none.length;
    return {groups, exclusive, best, union, infra, pending};
  }

  function summary(result, total, indices) {
    const {groups, best, union, infra, pending, exclusive} = result;
    const n = groups.all.length;
    const overlap = pending + infra - groups.excluded.length;
    const metrics = [
      [tr("可比题数","Comparable"), num(n) + " / " + num(total)],
      [tr("单模型最多通过","Best single model"), n ? num(best) : "—"],
      [tr("至少一个模型通过","Passed by any"), n ? num(union) : "—"],
      [tr("比最佳单模型多","Gain over best"), n ? "+" + num(union-best) : "—"]
    ];
    const counts = [
      pending && tr(`待评测 ${num(pending)}`, `${num(pending)} pending`),
      infra && tr(`环境异常 ${num(infra)}`, `${num(infra)} with infra errors`),
      overlap && tr(`两者重叠 ${num(overlap)}`, `${num(overlap)} with both`)
    ].filter(Boolean).join(tr("，",", "));
    const pair = indices.length===2 && n ? indices.map((i,j) =>
      esc(models[i].short_name) + tr(` 独家通过 ${taskCount(exclusive[j])}`,` alone passed ${taskCount(exclusive[j])}`)
    ).join(tr("，",", ")) + tr("。",". ") : "";
    return `<div class="cmp-stats">${facts(metrics)}</div>
      <p class="cmp-note">${pair ? `<b>${pair}</b>` : ""}${tr("仅比较所选模型均有通过、失败或超时记录的题。合并通过题目时按题号去重。",
        "Each selected model must have a pass, failure or timeout. The union counts each task once.")}
      ${counts ? tr(`排除 ${taskCount(groups.excluded.length)}（${counts}）。`,
        `Excluded ${taskCount(groups.excluded.length)} (${counts}).`) : ""}</p>`;
  }

  function heatmap(rows, indices) {
    if (!rows.length) return `<p class="empty">${tr("没有符合筛选条件的题目。","No tasks match these filters.")}</p>`;
    const first = state.page * pageSize;
    const page = rows.slice(first, first + pageSize);
    const pageCount = Math.ceil(rows.length / pageSize);
    const headers = indices.map(i => {
      const model = models[i];
      const name = model.short_name.split(/[ -]/)[0];
      const short = {MiniMax:"MM", DeepSeek:"DS"}[name] || name.slice(0,4);
      return `<th scope="col" title="${esc(model.short_name)}">
        <span class="cmp-long">${esc(model.short_name)}</span><span class="cmp-short">${esc(short)}</span></th>`;
    });
    const body = page.map(({task,codes}) => {
      const title = esc(primaryTitle(task)), id = esc(task.id);
      const cells = codes.map((code,j) => {
        const index = indices[j];
        const label = id+" · "+esc(models[index].short_name)+" · "+statusNames[code];
        return `<td><button class="cmp-cell ${code}" data-id="${id}" data-run="${index}" aria-label="${label}" title="${label}">
          <span aria-hidden="true">${symbols[code]}</span><span class="cmp-long">${statusNames[code]}</span></button></td>`;
      });
      return `<tr><th scope="row"><button class="cmp-task" data-id="${id}" aria-label="${id} · ${task.tier} · ${title}" title="${title}">
        <span class="num"><span class="cmp-long">RHV2_</span>${id.split("_").pop()}</span>
        <span class="cmp-tier">${task.tier}</span><span class="cmp-title">${title}</span></button></th>${cells.join("")}</tr>`;
    });
    return `<div class="cmp-key">${Object.entries(symbols).map(([code,mark]) =>
      `<span><b class="${code}">${mark}</b> ${statusNames[code]}</span>`).join("")}</div>
      <table class="cmp-table" aria-label="${tr("逐题跨模型对比","Model outcomes by task")}">
        <thead><tr><th scope="col">${tr("题目","Task")}</th>${headers.join("")}</tr></thead>
        <tbody>${body.join("")}</tbody>
      </table>
      <div class="between cmp-footer">
        <span>${tr("点选色块查看该次评测记录。","Select a cell for its evaluation record.")}</span>
        ${pageCount > 1 ? `<div class="row">
          <span class="num">${first+1}–${first+page.length} / ${num(rows.length)}</span>
          <button id="cmpPrev" class="iconbtn" aria-label="${tr("上一页","Previous page")}" ${state.page===0?"disabled":""}>${icon("back")}</button>
          <button id="cmpNext" class="iconbtn" aria-label="${tr("下一页","Next page")}" ${state.page===pageCount-1?"disabled":""}>${icon("right")}</button>
        </div>` : ""}
      </div>`;
  }

  function render() {
    const host = $("compare");
    const all = models.map((_,i) => i);
    state.selected ??= all;
    const indices = state.selected;
    const pair = ["kimi-k3.1-pro","minimax-m4"].map(id => modelIndex.get(id));
    const subset = tasks.filter(t => (!state.tier || t.tier===state.tier) && (!state.part || t.part===state.part));
    const result = compare(subset, indices);
    const {groups,exclusive} = result;
    const range = indices.length===3 ? "2" : `2–${indices.length-1}`;
    const labels = {
      none:tr("共同未通过","None passed"), solo:tr("独家通过","One passed"),
      shared:tr(`${range} 个模型通过`,`${range} models passed`), full:tr("全部通过","All passed"),
      all:tr("全部可比题","Comparable"), excluded:tr("已排除","Excluded")
    };
    const rows = state.filter==="solo" && state.winner!=="" ?
      groups.solo.filter(r => r.winner===Number(state.winner)) : groups[state.filter];
    const modelChoices = all.map(i => {
      const active = indices.includes(i);
      return `<button id="cmpModel${i}" data-cmp-model="${i}" aria-pressed="${active}" aria-disabled="${active && indices.length===2}">
        <span aria-hidden="true">${active ? "✓" : "+"}</span>${esc(models[i].short_name)}</button>`;
    });
    host.innerHTML = `
      <div class="between cmp-head">
        <h2>${tr("逐题热力图","Task heatmap")}</h2>
        <div class="tools">
          <select id="cmpTier" aria-label="${tr("对比难度","Compare by tier")}">${option("",tr("全部难度","All tiers"))}${tiers.map(t=>option(t,t)).join("")}</select>
          <select id="cmpPart" aria-label="${tr("对比分区","Compare by part")}">${option("",tr("全部分区","All parts"))}${DATA.parts.map(([p])=>option(p,partLabel(p))).join("")}</select>
        </div>
      </div>
      <div class="between cmp-controls">
        <div class="row cmp-models" role="group" aria-label="${tr("至少选两个模型","Select two or more models")}">${modelChoices.join("")}</div>
        <div class="row cmp-presets">
          <button id="cmpAll">${tr("全选","Select all")}</button>
          ${pair.every(i=>i!==undefined) ? `<button id="cmpPair">${tr("看互补示例","Example pair")} · Kimi + MiniMax</button>` : ""}
        </div>
      </div>
      <div aria-live="polite">${summary(result,subset.length,indices)}</div>
      <div class="between cmp-filters">
        <div class="seg" role="group" aria-label="${tr("对比结果","Comparison outcomes")}">${Object.entries(labels)
          .filter(([key])=>key!=="shared" || indices.length>2)
          .map(([key,label])=>`<button id="cmpFilter-${key}" data-cmp-filter="${key}" aria-pressed="${state.filter===key}">${label} <span class="num">${num(groups[key].length)}</span></button>`).join("")}</div>
        ${state.filter==="solo" ? `<select id="cmpWinner" aria-label="${tr("独家通过的模型","Only passing model")}">
          ${option("",tr("全部独家通过","All sole passes"))}${indices.map((i,j)=>option(i,models[i].short_name+" · "+num(exclusive[j]))).join("")}</select>` : ""}
      </div>
      ${heatmap(rows,indices)}`;
    $("cmpTier").value = state.tier;
    $("cmpPart").value = state.part;
    if ($("cmpWinner")) $("cmpWinner").value = state.winner;

    function refresh(id, paging=false) {
      if (!paging) state.page = 0;
      render();
      const control = $(id);
      if (control?.disabled) $(id==="cmpNext"?"cmpPrev":"cmpNext").focus({preventScroll:true});
      else control?.focus({preventScroll:true});
    }
    host.onchange = event => {
      const field = {cmpTier:"tier",cmpPart:"part",cmpWinner:"winner"}[event.target.id];
      if (!field) return;
      state[field] = event.target.value;
      refresh(event.target.id);
    };
    host.onclick = event => {
      const button = event.target.closest("button");
      if (!button || button.hasAttribute("data-id") || button.getAttribute("aria-disabled")==="true") return;
      const {id,dataset} = button;
      if (id==="cmpPrev" || id==="cmpNext") {
        state.page += id==="cmpNext" ? 1 : -1;
        return refresh(id,true);
      }
      if (id==="cmpAll") state.selected = all;
      else if (id==="cmpPair") {
        state.selected = pair;
        state.filter = "solo";
        state.tier = state.part = "";
      } else if (dataset.cmpModel!==undefined) {
        const index = Number(dataset.cmpModel);
        state.selected = indices.includes(index) ? indices.filter(i => i!==index) :
          all.filter(i => i===index || indices.includes(i));
      } else if (dataset.cmpFilter) state.filter = dataset.cmpFilter;
      else return;
      if (state.selected.length===2 && state.filter==="shared") state.filter = "solo";
      state.winner = "";
      refresh(id);
    };
  }

  return render;
})();

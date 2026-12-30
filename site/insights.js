"use strict";

// Presentation only. The public bundle contains no model submissions.
const Insights = (() => {
  let selected = 0, page = 0;
  const repairs = new Set();
  const limit = 5;
  function link(view, id, index) {
    return "#" + view + "?" + new URLSearchParams({task:id, model:models[index].model_id});
  }
  const value = (label,main,sub="") => `<span class="cv-value"><small>${label}</small><b>${main}</b>${sub ? `<span>${sub}</span>` : ""}</span>`;
  function breakdownRow(m, i) {
    const a = analysis.models[i], n = analysis.total;
    const segments = [
      ["closed", a.closed], ["blocked", a.blocked], ["uncertain", a.uncertain],
      ["F", m.failed], ["T", m.timeouts], ["E", m.infra_errors], ["U", m.pending]
    ];
    const parts = segments.filter(([,count])=>count).map(([key,count])=>
      `<i class="cv-${key}" style="width:${100*count/n}%"></i>`).join("");
    return `<button type="button" class="cv-row" data-coverage="${i}" aria-pressed="${i===selected}">
      <span class="cv-name">${esc(m.short_name)}${m.done<n ? status(m) : ""}</span>
      ${value("Pass@1",pct(m.pass_rate_of_done),m.passed+"/"+m.done)}
      <span class="cv-chart">
        <span class="cv-main"><strong>${pct(a.closed/n)}</strong><span>${a.closed}/${n} ${tr("闭合","closed")}</span></span>
        <span class="cv-strip" aria-hidden="true">${parts}</span>
      </span>
      ${value(tr("受阻","Blocked"),a.blocked)}
      ${value(tr("核心闭合","Core closed"),pct(a.coreClosed/analysis.coreTotal,1),a.coreClosed+"/"+analysis.coreTotal)}
      ${icon("down")}</button>`;
  }

  function render(index = selected) {
    if (index !== selected) { selected=index; page=0; repairs.clear(); }
    const n = analysis.total;
    const keys = [
      ["closed",tr("依赖闭合","Closed")],["blocked",tr("单题通过但受阻","Passed, blocked")],
      ["uncertain",tr("前置待确认","Uncertain")],...["F","T","E","U"].map(k=>[k,statusNames[k]])
    ];
    $("coverage").innerHTML=`<div class="intro">
        <h1>${tr("从单题通过到证明闭合","From individual passes to proof coverage")}</h1>
        <p>${tr("每题单独评测时可以使用上游定理的声明。只有模型通过本题和全部直接、间接前置任务，才计为依赖闭合。",
          "Tasks are graded with upstream signatures available. A task counts as closed only when the same model passed it and every direct and indirect prerequisite.")}</p>
      </div>
      <article class="box cv-figure">
        <div class="between">
          <h2>${tr("单题通过结果","Individual passes")}</h2>
          <div class="tools"><select id="flowModel" aria-label="${tr("选择图示模型","Select model for diagram")}">${models.map((x,i)=>option(i,x.short_name)).join("")}</select>
          <button class="btn" id="exportFlow">${icon("download")} ${tr("保存图片","Save chart")}</button></div>
        </div>
        <div id="flowFigure" aria-live="polite"></div>
        <div class="between cv-caption"><span id="flowText"></span>
          <button id="toGap" class="link">${tr("查看该模型的证明瓶颈","Explore this model’s bottlenecks")} ${icon("down")}</button></div>
      </article>
      <article class="box section">
        <div class="between"><h2>${tr("依赖闭合覆盖率","Dependency-closed coverage")}</h2>
        <a class="link" href="#certificate">${tr("参考解验证报告","Reference verification")} ${icon("arrow")}</a></div>
        <div class="legend cv-keys">${keys.map(([key,label])=>`<span class="dotlabel"><i class="cv-${key}"></i>${label}</span>`).join("")}</div>
        <div class="cv-head"><span>${tr("模型 · 选行查看瓶颈","Model · select to inspect")}</span><span>Pass@1</span>
          <span>${tr("依赖闭合 / 全部任务","Closed / all tasks")}</span>
          <span>${tr("受阻","Blocked")}</span><span>${tr("核心闭合 · New","Core · New")}</span></div>
        <div id="cvRows">${models.map(breakdownRow).join("")}</div>
        <details class="cv-method"><summary>${icon("down")} ${tr("分母、核心范围与数据缺口","Denominators, core scope and missing data")}</summary>
          <p>${tr(`Pass@1 使用已评测题数作分母，沿用原榜单。依赖闭合始终以 ${n} 题为分母。模型已过本题但上游存在失败或超时，记作受阻。若上游仅缺环境异常或待测结果，记作前置待确认。缺数据时，展示的是已确认闭合数的下界。`,
          `Pass@1 uses the leaderboard’s evaluated count. Coverage always uses ${n} tasks. A pass with a failed or timed-out ancestor is blocked. If only infrastructure errors or pending outcomes stand in the way, closure is uncertain. Missing data makes the confirmed count a lower bound.`)}</p>
          <p>${tr(`核心闭合以网页 New 分区的 ${analysis.coreTotal} 题为代理，前置检查仍跨越所有分区。每题权重相同，无法由此推算已完成的数学工作量。`,
          `Core coverage uses the site’s ${analysis.coreTotal} New tasks as a proxy, checking prerequisites across every part. Tasks have equal weight. These counts do not measure mathematical work completed.`)}</p>
        </details>
      </article>
      <article id="cvDetail" class="box section"></article>`;
    $("flowModel").onchange = event => selectModel(Number(event.target.value));
    $("exportFlow").onclick = download;
    $("toGap").onclick = () => $("cvDetail").scrollIntoView({block:"start"});
    $("cvRows").onclick = event => {
      const row = event.target.closest("[data-coverage]");
      if (!row) return;
      selectModel(Number(row.dataset.coverage));
      $("toGap").click();
    };
    drawFlow();
    detail();
  }

  function selectModel(index) {
    if (selected!==index) repairs.clear();
    selected=index; page=0;
    for (const b of $("cvRows").children) b.setAttribute("aria-pressed",Number(b.dataset.coverage)===index);
    history.replaceState(null,"","#coverage?model="+encodeURIComponent(models[selected].model_id));
    drawFlow();
    detail();
  }

  function diagram(options) {
    return ProofFlow.svg(models[selected],analysis.models[selected],analysis.total,DATA.updated_at.slice(0,10),chinese,options);
  }
  function drawFlow() {
    const m=models[selected], a=analysis.models[selected];
    $("flowModel").value=String(selected);
    const night=document.documentElement.dataset.theme==="dark";
    $("flowFigure").innerHTML=diagram({night})+diagram({night,mobile:true});
    $("flowText").innerHTML=tr(
      `依赖闭合 <b>${a.closed}/${analysis.total}（${pct(a.closed/analysis.total)}）</b>。按导入图推算，模型完整拼接未验证。`,
      `<b>${a.closed}/${analysis.total} closed (${pct(a.closed/analysis.total)})</b> by task imports. Full model assembly unverified.`);
  }

  // The export always includes the model, snapshot date, denominator and caveat.
  function download() {
    const image=new Image();
    const name="RH-Partition-"+models[selected].model_id+"-"+DATA.updated_at.slice(0,10)+(chinese?"-zh":"-en");
    const url=URL.createObjectURL(new Blob([diagram({print:true})],{type:"image/svg+xml;charset=utf-8"}));
    function save(href, format) {
      const a=document.createElement("a");
      a.href=href; a.download=name+"."+format; a.click();
      setTimeout(()=>{ URL.revokeObjectURL(url); URL.revokeObjectURL(href); },30000);
    }
    image.onload=()=>{
      const canvas=document.createElement("canvas");
      canvas.width=2400; canvas.height=1260;
      canvas.getContext("2d").drawImage(image,0,0,2400,1260);
      canvas.toBlob(blob=>blob ? save(URL.createObjectURL(blob),"png") : save(url,"svg"));
    };
    image.onerror=()=>save(url,"svg");
    image.src=url;
  }

  function detail() {
    const m=models[selected], a=analysis.models[selected];
    const list=a.bottlenecks, pages=Math.ceil(list.length/limit);
    const values=[
      [tr("已闭合","Closed"),a.closed],
      [tr("单题过 · 受阻","Passed · blocked"),a.blocked],
      [tr("前置待确认","Uncertain"),a.uncertain],
      [tr("失败 / 超时","Failed / timeout"),m.failed+" / "+m.timeouts],
      [tr("异常 / 待测","Infra / pending"),m.infra_errors+" / "+m.pending]
    ];
    $("cvDetail").innerHTML=`<div class="between"><h2>${tr("证明瓶颈","Proof bottlenecks")}</h2>
      <select id="cvSelect" aria-label="${tr("瓶颈分析模型","Model for bottlenecks")}">${models.map((x,i)=>option(i,x.short_name)).join("")}</select></div>
      <div class="cv-facts">${facts(values)}</div>
      <p class="cv-context">${tr(`核心分区 ${analysis.coreTotal} 题中，单题通过 ${a.corePassed} 题，依赖闭合 ${a.coreClosed} 题，环境异常或待测 ${a.coreUnknown} 题。`,
        `Of ${analysis.coreTotal} core tasks, ${a.corePassed} passed independently and ${a.coreClosed} are closed. ${a.coreUnknown} have infrastructure errors or pending results.`)}</p>
      <h3>${tr("哪些缺口影响最大？","Which gaps have the most impact?")}</h3>
      <p class="cv-context">${tr("新增闭合数衡量单题瓶颈。只把这一题改为通过，其他成绩保持不变，统计新增的闭合题数，含本题。下游总数包含间接依赖，按题号去重。多个缺口的影响可能重叠。",
        "Gain counts newly closed tasks, including the task itself, if only this result changed to pass. Reach counts unique direct and indirect descendants. Impacts can overlap.")}</p>
      <div id="scenario" ${list.length ? "" : "hidden"}>
        <div class="between">
          <strong>${tr("假设补齐 · 仅作推算","What if these tasks passed? · Estimate")}</strong>
          <button class="link" id="clearRepairs">${tr("清空选择","Clear selection")}</button>
        </div>
        <div id="scenarioText" aria-live="polite"></div>
        <div class="cv-projection" aria-hidden="true"><i style="width:${100*a.closed/analysis.total}%"></i><i id="cvDelta"></i></div>
        <div class="row" id="scenarioChoices"></div>
      </div>
      <div id="cvList" aria-live="polite"></div>
      <div class="between cv-footer"><span class="muted" id="cvCount"></span>
        <div class="tools" ${pages<=1?"hidden":""}><button class="iconbtn" id="cvPrev" aria-label="${tr("上一页","Previous page")}">${icon("back")}</button>
        <button class="iconbtn" id="cvNext" aria-label="${tr("下一页","Next page")}">${icon("arrow")}</button></div>
        <a class="link" href="#matrix">${tr("对比各模型的解题情况","Compare model outcomes")} ${icon("arrow")}</a></div>`;
    $("cvSelect").value=String(selected);
    $("cvSelect").onchange=e=>{
      selectModel(Number(e.target.value));
      $("cvSelect").focus({preventScroll:true});
    };
    function recalculate() {
      const n=repairs.size ? a.projectedClosed(repairs) : a.closed;
      $("cvDelta").style.width=100*(n-a.closed)/analysis.total+"%";
      $("clearRepairs").disabled=!repairs.size;
      $("scenarioText").innerHTML=repairs.size ?
        tr(`已选 ${repairs.size} 题，闭合数从 ${a.closed} 变为 <b>${n} / ${analysis.total}</b>（+${n-a.closed}）。模拟结果不代表拼接验证通过。`,
           `${repairs.size} selected. Closed tasks would change from ${a.closed} to <b>${n} / ${analysis.total}</b> (+${n-a.closed}). Assembly remains unverified.`) :
        tr("在下方点选一题或多题，查看依赖重叠后的合计增益。","Select one or more gaps below to see their joint impact.");
      $("scenarioChoices").innerHTML=Array.from(repairs).map(id=>
        `<button class="tag num" data-remove="${esc(id)}" aria-label="${tr("取消","Remove")} ${esc(id)}">${esc(id)} ×</button>`).join("");
      for (const button of $("cvList").querySelectorAll("[data-repair]")) {
        const checked=repairs.has(button.dataset.repair);
        button.setAttribute("aria-pressed",checked);
        button.textContent=checked?tr("✓ 已选","✓ Selected"):tr("＋ 补齐","＋ Add");
      }
    }
    $("clearRepairs").onclick=()=>{ repairs.clear(); recalculate(); };
    $("scenarioChoices").onclick=event=>{
      const b=event.target.closest("[data-remove]");
      if (b) { repairs.delete(b.dataset.remove); recalculate(); }
    };
    $("cvList").onclick=event=>{
      const b=event.target.closest("[data-repair]");
      if (!b) return;
      const id=b.dataset.repair;
      if (repairs.has(id)) repairs.delete(id);
      else repairs.add(id);
      recalculate();
    };
    function showPage() {
      const start=page*limit, rows=list.slice(start,start+limit);
      $("cvList").innerHTML=rows.map(({id,gain,impact})=>{
        const t=byID.get(id), code=record(m,t)[0];
        return `<div class="cv-gap"><button data-id="${id}" data-run="${selected}">
          <span class="row"><strong class="num">${id}</strong>${tierChip(t.tier)}<span class="dotlabel ${code}"><i class="dot"></i>${statusNames[code]}</span></span>
          <span>${esc(primaryTitle(t))}</span></button>
          ${value(tr("下游总数","Reach"),num(impact))}
          ${value(tr("新增闭合","Gain"),"+"+num(gain))}
          <div class="cv-actions"><button class="btn" data-repair="${esc(id)}" aria-label="${tr("假设补齐","Assume pass for")} ${esc(id)}"></button>
          <a class="link" href="${esc(link("dag",id,selected))}">${tr("看依赖","Graph")} ${icon("arrow")}</a></div></div>`;
      }).join("") || `<p class="empty">${tr("没有失败或超时的记录。","No failures or timeouts recorded.")}</p>`;
      $("cvCount").textContent=rows.length?`${start+1}–${start+rows.length} / ${taskCount(list.length)}`:"";
      $("cvPrev").disabled=page===0;
      $("cvNext").disabled=page+1>=pages;
      recalculate();
    }
    $("cvPrev").onclick=()=>{ page--; showPage(); };
    $("cvNext").onclick=()=>{ page++; showPage(); };
    showPage();
  }

  function report(task, index) {
    const m=models[index], a=analysis.models[index], id=task.id;
    const [code,tokens]=record(m,task), state=a.status.get(id);
    const why={
      F:tr("本次尝试结束时没有有效证明。当前记录无法确定具体失败原因。","The attempt ended without a valid proof. The cause is unknown."),
      T:tr(`达到每题 ${timeout}的时限。`,`The attempt reached the ${timeout} wall-clock limit.`),
      E:tr("环境或上游接口异常，无法据此判断证明能力。","Infrastructure or API error. No proof-quality conclusion is available."),
      U:tr("尚无本题评测结果。","This task has no published result yet."),
      closed:tr("本题及全部前置任务均独立通过。","This task and every prerequisite passed independently."),
      blocked:tr("本题单独通过，但有前置任务失败或超时。","Passed in isolation. Some prerequisites failed or timed out."),
      uncertain:tr("本题单独通过，部分前置任务待测或遇到环境异常。","Passed independently. Some upstream outcomes are pending or unavailable.")
    };
    const upstream=analysis.up.get(id), gaps=a.blockedBy(id);
    const unknown=Array.from(upstream).filter(k=>["E","U"].includes(a.status.get(k)));
    const labels=[[tr("去重 Token","Unique tokens"),tokens==null?"—":num(tokens)],
      [tr("间接及直接下游","All descendants"),num(analysis.down.get(id).size)]];
    if (a.gain.has(id)) labels.push([tr("仅补本题新增闭合","Gain if repaired"),"+"+a.gain.get(id)]);
    const parents=(ids,title)=>ids.length?`<div class="row cv-ancestors"><span>${title} · ${ids.length}</span>
      ${ids.sort().slice(0,5).map(k=>`<button class="tag" data-id="${esc(k)}" data-run="${index}">${esc(k)}</button>`).join("")}
      ${ids.length>5?"…":""}</div>`:"";
    return `<div class="between">
      <strong>${tr(["F","T"].includes(code)?"失败案例":"评测记录",["F","T"].includes(code)?"Failure report":"Run record")}</strong>
      <select id="reportModel" aria-label="${tr("选择评测记录","Select model run")}">${models.map((x,i)=>option(i,x.short_name)).join("")}</select></div>
      <p class="row"><span class="dotlabel ${code}"><i class="dot"></i>${statusNames[code]}</span><small>${esc(harnessName(m))}</small></p>
      <p>${why[state]}</p>${facts(labels)}
      ${parents(gaps,tr("上游失败或超时","Failed or timed-out ancestors"))}
      ${parents(unknown,tr("上游记录缺失","Unavailable upstream"))}
      ${code==="U"?"":`<p class="cv-evidence">${tr("公开数据仅含结果与去重 Token，未提供模型提交代码、Lean 日志、工具轨迹或实测耗时。","The public record contains only outcome and unique tokens. Submitted code, Lean logs, tool traces and elapsed time are unavailable.")}</p>`}
      <div class="between"><a class="link" data-to-dag href="${esc(link("dag",id,index))}">${tr("查看依赖图","Inspect graph")} ${icon("arrow")}</a>
      <button class="link" data-share>${icon("copy")} ${tr("复制记录链接","Copy record link")}</button></div>`;
  }

  function mountReport(task,index) {
    const container=$("runReport");
    container.innerHTML=report(task,index);
    $("reportModel").value=String(index);
    $("reportModel").onchange=event=>{
      mountReport(task,Number(event.target.value));
      $("reportModel").focus({preventScroll:true});
    };
    container.querySelector("[data-share]").onclick=async event=>{
      const button=event.currentTarget, original=button.innerHTML;
      const target=new URL(link("explorer",task.id,index), location.href);
      target.searchParams.set("lang", chinese?"zh":"en");
      try {
        await navigator.clipboard.writeText(target.href);
        button.textContent=tr("链接已复制","Copied");
        setTimeout(()=>{ button.innerHTML=original; },2000);
      } catch {
        const input=document.createElement("input");
        input.value=target.href;
        input.readOnly=true;
        input.setAttribute("aria-label",tr("记录链接","Record link"));
        button.replaceWith(input);
        input.select();
      }
    };
  }
  return {render,mountReport,drawFlow};
})();

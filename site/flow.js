"use strict";

// A single branching flow for independent passes. Each band's width is
// proportional to its task count. The small layout rotates the geometry only.
const ProofFlow = (() => {
  const sans = "'Helvetica Neue', Arial, 'PingFang SC', 'Noto Sans CJK SC', sans-serif";
  const serif = "Georgia, 'Songti SC', 'Noto Serif CJK SC', serif";
  const light = {ink:"#172437", sub:"#48566a", closed:"#205ea6", blocked:"#96621f", uncertain:"#5b677a", paper:"#f8f9fb"};
  const dark = {ink:"#ecf1f8", sub:"#c4cedc", closed:"#92bfef", blocked:"#ebbd78", uncertain:"#a5b2c5", paper:"#182232"};
  const escape = s=>String(s).replaceAll("&","&amp;").replaceAll("<","&lt;").replaceAll(">","&gt;");
  const label = (x,y,text,size,color,anchor="start",weight=400,font=sans)=>
    `<text x="${x}" y="${y}" fill="${color}" text-anchor="${anchor}" font-family="${font}" font-size="${size}" font-weight="${weight}">${escape(text)}</text>`;

  function svg(m,a,total,date,zh,{mobile=false,print=false,night=false}={}) {
    const c=night?dark:light, t=(cn,en)=>zh?cn:en;
    const rows = [
      [a.closed,c.closed,t("依赖闭合","Closed"),t("本题及所有前置均已通过","All prerequisites passed")],
      [a.blocked,c.blocked,t("依赖受阻","Blocked"),t("有前置任务失败或超时","Failed or timed-out prerequisite")],
      [a.uncertain,c.uncertain,t("待确认","Uncertain"),t("前置记录不全","Incomplete upstream results")]
    ].filter(([n])=>n>0);
    const pct = v=>(100*v).toFixed(2)+"%";
    const counts=rows.map(([n,,title])=>title+" "+n).join(" · ");
    const title=t(`${m.short_name} 单题通过 ${m.passed} 题，${counts}`,`${m.short_name} · ${m.passed} passed · ${counts}`);
    const width=mobile?350:1040, height=mobile?264:rows.length>2?324:248;
    const mid=(mobile?width:height)/2, extent=mobile?(rows.length>2?109:157):116;
    const x0=mobile?81:228, x1=mobile?195:688;
    const xy=(x,y)=>mobile?y+" "+x:x+" "+y;
    const bar=(x,y,span,color)=>`<rect x="${mobile?y:x}" y="${mobile?x:y}" width="${mobile?span:6}" height="${mobile?6:span}" rx="1" fill="${color}"/>`;
    let flow="", start=mid-extent/2;
    const a1=x0+(x1-x0)*.49, a2=x1-(x1-x0)*.49;
    for(const [i,[n,color,name,hint]] of rows.entries()){
      const center=mobile?(i+.5)*width/rows.length:(i+.5)*height/rows.length;
      const size=n*extent/m.passed, end=center-size/2;
      const id="flow-"+(mobile?"m":"w")+i;
      const line=(y,z)=>`M${xy(x0,y)} C${xy(a1,y)} ${xy(a2,z)} ${xy(x1,z)}`;
      const path=line(start,end)+` L${xy(x1,end+size)} C${xy(a2,end+size)} ${xy(a1,start+size)} ${xy(x0,start+size)} Z`;
      flow+=`<defs><linearGradient id="${id}" x2="${mobile?0:1}" y2="${mobile?1:0}">
        <stop stop-color="${c.closed}" stop-opacity=".14"/><stop offset="1" stop-color="${color}" stop-opacity=".45"/>
        </linearGradient></defs><path d="${path}" fill="url(#${id})"/>`;
      const lines=Math.ceil(size/5);
      for(let k=0;k<=lines;k++){
        const d=size*k/lines;
        flow+=`<path d="${line(start+d,end+d)}" fill="none" stroke="${color}" stroke-width="${k===0||k===lines?1.3:.68}" opacity="${k===0||k===lines ? .84:.47}"/>`;
      }
      flow+=bar(x1,end,size,color);
      if(mobile){
        flow+=label(center,230,n,27,color,"middle",600)+label(center,252,name,15,c.ink,"middle",600);
      }else{
        flow+=label(x1+30,center+11,n,42,color,"start",600,serif)
          +label(x1+135,print?center-3:center+7,name,21,color,"start",600)
          +(print?label(x1+135,center+21,hint,zh?15:13,c.sub):"");
      }
      start+=size;
    }
    flow+=bar(x0-6,mid-extent/2,extent,c.closed);
    const source=t("单题通过","Individual passes");
    if(mobile){
      flow+=label(mid,19,source,15,c.sub,"middle",500)+label(mid,51,m.passed+" / "+m.done,29,c.ink,"middle",600)
        +label(mid,69,"Pass@1  "+pct(m.pass_rate_of_done),13,c.sub,"middle");
    }else{
      flow+=label(x0-33,mid-41,source,20,c.sub,"end",500)
        +label(x0-33,mid+16,m.passed,64,c.ink,"end",600,serif)
        +label(x0-33,mid+48,"Pass@1   "+pct(m.pass_rate_of_done),18,c.sub,"end");
    }
    let content=flow;
    if(print){
      const heading=t("黎曼猜想形式化证明评测","A Lean benchmark for the Riemann Hypothesis");
      const denominator=t(`Lean 逐题验证   ·   已评测 ${m.done} / ${total} 题   ·   依赖闭合覆盖率 ${pct(a.closed/total)}`,
        `${m.done} of ${total} Lean tasks evaluated    ·    Dependency-closed coverage ${pct(a.closed/total)}`);
      const note=t("按任务导入图统计，模型解答尚无完整拼接验证结果。","Based on task imports. No verified assembly of the model’s proofs is available.");
      content=`<rect width="1200" height="630" fill="${c.paper}"/>
        <path stroke="#cbd3df" d="M64 95H1136M64 539H1136"/>
        <path transform="translate(65,31)" d="M2 14 20 3 38 14 20 25ZM2 21 20 10 38 21 20 32ZM2 28 20 17 38 28 20 39Z" stroke="${c.closed}" stroke-width="2" fill="none"/>
        ${label(118,62,"RH-Partition",32,c.ink,"start",600,serif)}
        ${label(1136,61,m.short_name+"   ·   "+date,21,c.closed,"end",600)}
        ${label(64,158,heading,zh?44:40,c.ink,"start",600,serif)}
        ${label(66,203,denominator,23,c.sub)}
        <g transform="translate(55,${368-height*.48}) scale(.96)">${flow}</g>
        ${label(64,585,note,zh?19:17,c.sub)}
        ${label(1136,585,"qian2333.github.io/RH-Partition",19,c.closed,"end",500)}`;
    }
    const dims=print?"1200 630":width+" "+height;
    return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${dims}" ${print?'width="1200" height="630"':""} role="img"><title>${escape(title)}</title>${content}</svg>`;
  }
  return {svg};
})();
if (typeof module !== "undefined" && module.exports) module.exports=ProofFlow;

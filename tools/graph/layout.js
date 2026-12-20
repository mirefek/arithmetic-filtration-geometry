const palette = {
  RankModule:"#306aa6", Place:"#31784f", Filtration:"#147d83",
  ValuedLattice:"#28868c", CatZero:"#5a68a2", Profile:"#8055a5",
  Gaussian:"#947019", Adelic:"#ba4b38", ModP:"#257d99",
  Probability:"#8b60aa", NumberField:"#4b5c9d", LinearAlgebra:"#406d70",
  Definitions:"#707b82", Other:"#697889"
};
const moduleOrder = Object.keys(palette);
const structural = new Set(["class","structure","inductive"]);
const byId = new Map(data.nodes.map(n => [n.id,n]));
const esc = v => String(v).replace(/[&<>"']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&apos;"}[c]));
function reduced(edges) {
  const adjacency = new Map();
  for (const e of edges) {
    if (!adjacency.has(e.source)) adjacency.set(e.source,[]);
    adjacency.get(e.source).push(e);
  }
  return edges.filter(e=>{
    if(e.kind==="extends") return true;
    const visited = new Set([e.source]), stack = (adjacency.get(e.source)||[]).filter(f=>f!==e).map(f=>f.target);
    while(stack.length){
      const n=stack.pop();
      if(n===e.target) return false;
      if(visited.has(n)) continue;
      visited.add(n);
      stack.push(...(adjacency.get(n)||[]).map(f=>f.target));
    }
    return true;
  });
}
function wrap(label,limit=30) {
  const parts=label.replace(/([a-z0-9])([A-Z])/g,"$1\u200b$2").replace(/\./g,".\u200b").replace(/ /g," \u200b").split("\u200b");
  let lines=[],line="";
  for(let part of parts){
    while(part.length>limit){if(line){lines.push(line);line="";}lines.push(part.slice(0,limit));part=part.slice(limit);}
    if(line.length+part.length>limit){lines.push(line);line="";}
    line+=part;
  }
  if(line)lines.push(line);
  if(lines.length>3){lines=lines.slice(0,3);lines[2]=lines[2].slice(0,limit-1)+"…";}
  return lines;
}
const CARD_H=82, ROW_STEP=174;
function components(nodes,edges){
  const adj=new Map(nodes.map(n=>[n.id,[]]));
  for(const e of edges){adj.get(e.source).push(e.target);adj.get(e.target).push(e.source);}
  const remaining=new Set(adj.keys()),groups=[];
  while(remaining.size){
    const id=remaining.values().next().value, queue=[id];remaining.delete(id);
    for(const n of queue)for(const t of adj.get(n))if(remaining.delete(t))queue.push(t);
    const ids=new Set(queue);
    groups.push({nodes:nodes.filter(n=>ids.has(n.id)),edges:edges.filter(e=>ids.has(e.source))});
  }
  return groups;
}
// Sugiyama layout: assign ranks, expand long edges into adjacent-rank segments,
// minimize crossings by barycenter sweeps, then compact the rows.
function layoutComponent(nodes,edges,essential) {
  const vertices=new Map(), rank=new Map(), depth=new Map();
  const outgoing=new Map(nodes.map(n=>[n.id,[]])), incoming=new Map(nodes.map(n=>[n.id,[]]));
  for(const e of edges){outgoing.get(e.source).push(e.target);incoming.get(e.target).push(e.source);}
  const pending=new Map(nodes.map(n=>[n.id,incoming.get(n.id).length]));
  const topo=nodes.filter(n=>!pending.get(n.id)).map(n=>n.id);
  for(const v of topo){
    rank.set(v,Math.max(0,...incoming.get(v).map(s=>rank.get(s)+1)));
    for(const t of outgoing.get(v)){pending.set(t,pending.get(t)-1);if(!pending.get(t))topo.push(t);}
  }
  if(topo.length!==nodes.length)throw Error("Unexpected cycle in definition graph");
  for(const v of topo.slice().reverse())depth.set(v,Math.max(0,...outgoing.get(v).map(t=>depth.get(t)+1)));
  const last=Math.max(0,...rank.values());
  // Place vertices with slack near their neighbors while balancing rank widths.
  const loads=Array(last+1).fill(0);
  for(const n of nodes){
    const lines=wrap(n.label),w=Math.max(154,Math.max(...lines.map(s=>s.length))*8.1+28);
    vertices.set(n.id,{id:n.id,node:n,lines,w,rank:rank.get(n.id),prev:[],next:[]});
    loads[rank.get(n.id)]+=w+24;
  }
  for(let pass=0;pass<6;pass++){
    for(const id of pass%2?topo:topo.slice().reverse()){
      const v=vertices.get(id),size=v.w+24;
      if(!incoming.get(id).length)continue;
      const lo=Math.max(0,...incoming.get(id).map(s=>rank.get(s)+1));
      const hi=Math.min(last,...outgoing.get(id).map(t=>rank.get(t)-1));
      if(lo===hi)continue;
      loads[rank.get(id)]-=size;
      let best=rank.get(id),cost=Infinity;
      for(let r=lo;r<=hi;r++){
        const span=incoming.get(id).reduce((s,t)=>s+r-rank.get(t),0)+outgoing.get(id).reduce((s,t)=>s+rank.get(t)-r,0);
        const value=span*0.65+loads[r]/270;
        if(value<cost){best=r;cost=value;}
      }
      rank.set(id,best);v.rank=best;loads[best]+=size;
    }
  }
  const layers=Array.from({length:last+1},()=>[]);
  for(const v of vertices.values())layers[v.rank].push(v);
  for(const layer of layers)layer.sort((a,b)=>moduleOrder.indexOf(a.node.module)-moduleOrder.indexOf(b.node.module)||a.node.line-b.node.line);
  const routes=[];
  for(const [i,e] of edges.entries()){
    const weight=e.kind==="extends"?7:essential.has(e.source+"\n"+e.target)?1:0.09;
    const chain=[vertices.get(e.source)];
    for(let r=rank.get(e.source)+1;r<rank.get(e.target);r++){
      const v={id:"dummy:"+i+":"+r,w:weight<1?3:6,rank:r,prev:[],next:[],weight};
      layers[r].push(v);chain.push(v);
    }
    chain.push(vertices.get(e.target));
    for(let j=1;j<chain.length;j++){
      const a=chain[j-1],b=chain[j];
      a.next.push({v:b,weight});b.prev.push({v:a,weight});
    }
    routes.push({edge:e,chain,weight});
  }
  const position=()=>{for(const l of layers)l.forEach((v,i)=>{v.order=i;v.rel=(i+.5)/l.length;});};
  // Count weighted crossings by inversion counting on consecutive layers.
  function crossings(){
    let total=0;
    for(let r=0;r<layers.length-1;r++){
      const size=layers[r+1].length+2,bit=Array(size+1).fill(0);let sum=0;
      const get=i=>{let s=0;for(;i>0;i-=i&-i)s+=bit[i];return s;};
      const add=(i,w)=>{for(;i<=size;i+=i&-i)bit[i]+=w;};
      for(const v of layers[r]){
        for(const e of v.next)total+=e.weight*(sum-get(e.v.order+1));
        for(const e of v.next){add(e.v.order+1,e.weight);sum+=e.weight;}
      }
    }
    return Math.max(0,total);
  }
  position();let best=layers.map(l=>l.slice()),bestScore=crossings();
  for(let pass=0;pass<22;pass++){
    const step=pass%2?-1:1;
    for(let r=step===1?1:layers.length-2;r>=0&&r<layers.length;r+=step){
      const key=step===1?"prev":"next", layer=layers[r];
      for(const v of layer){
        const links=v[key];
        const weight=links.reduce((s,e)=>s+e.weight,0);
        v.score=weight?links.reduce((s,e)=>s+e.v.rel*e.weight,0)/weight:v.rel;
      }
      layer.sort((a,b)=>a.score-b.score||a.order-b.order);
      layer.forEach((v,i)=>{v.order=i;v.rel=(i+.5)/layer.length;});
    }
    const score=crossings();
    if(score<bestScore){bestScore=score;best=layers.map(l=>l.slice());}
  }
  for(let r=0;r<layers.length;r++)layers[r]=best[r];
  position();
  const gap=(a,b)=>a.node&&b.node?34:a.node||b.node?14:3;
  const separation=(a,b)=>(a.w+b.w)/2+gap(a,b);
  for(const l of layers){
    if(!l.length)continue;
    l[0].x=l[0].w/2;
    for(let i=1;i<l.length;i++)l[i].x=l[i-1].x+separation(l[i-1],l[i]);
    const center=(l.at(-1).x+l.at(-1).w/2)/2;
    for(const v of l)v.x-=center;
  }
  // Weighted isotonic row compaction keeps the selected order and minimum gaps
  // while aligning each vertex with its adjacent ranks.
  function compact(layer){
    if(!layer.length)return;
    const offsets=[0],blocks=[];
    for(let i=1;i<layer.length;i++)offsets[i]=offsets[i-1]+separation(layer[i-1],layer[i]);
    for(let i=0;i<layer.length;i++){
      const v=layer[i],links=[...v.prev,...v.next];
      const inertia=v.node?2:0.1;
      const weight=inertia+links.reduce((s,e)=>s+e.weight,0);
      const target=(v.x*inertia+links.reduce((s,e)=>s+e.v.x*e.weight,0))/weight;
      blocks.push({start:i,end:i,w:weight,value:target-offsets[i]});
      while(blocks.length>1&&blocks.at(-2).value>blocks.at(-1).value){
        const b=blocks.pop(),a=blocks.pop();
        blocks.push({start:a.start,end:b.end,w:a.w+b.w,value:(a.w*a.value+b.w*b.value)/(a.w+b.w)});
      }
    }
    for(const b of blocks)for(let i=b.start;i<=b.end;i++)layer[i].x=b.value+offsets[i];
  }
  for(let pass=0;pass<18;pass++)for(const layer of pass%2?layers.slice().reverse():layers)compact(layer);
  const all=layers.flat(),left=Math.min(...all.map(v=>v.x-v.w/2)),right=Math.max(...all.map(v=>v.x+v.w/2));
  for(const v of all){v.x-=left;v.y=v.rank*ROW_STEP+CARD_H/2;}
  // Distinct ports on each card keep parallel arrows legible.
  for(const v of vertices.values()){
    const sortLinks=(a,b)=>a.v.x-b.v.x;
    const out=v.next.slice().sort(sortLinks),ins=v.prev.slice().sort(sortLinks);
    const offsets=ls=>new Map(ls.map((e,i)=>[e.v.id,(i-(ls.length-1)/2)*Math.min(14,(v.w-30)/Math.max(1,ls.length-1))]));
    v.outPorts=offsets(out);v.inPorts=offsets(ins);
  }
  return {vertices,routes,all,width:right-left,height:last*ROW_STEP+CARD_H,crossings:bestScore};
}
function graph(mode,showRedundant,showInstances,filteredIds=null) {
  let nodes=data.nodes.filter(n=>(mode==="all"||structural.has(n.kind))&&(showInstances||n.kind!=="instance"));
  if(filteredIds)nodes=nodes.filter(n=>filteredIds.has(n.id));
  let ids=new Set(nodes.map(n=>n.id));
  let edges=data.edges.filter(e=>ids.has(e.source)&&ids.has(e.target)&&(mode!=="inheritance"||e.kind==="extends"));
  if(mode==="inheritance"){ids=new Set(edges.flatMap(e=>[e.source,e.target]));nodes=nodes.filter(n=>ids.has(n.id));}
  const unfiltered=edges.length,ess=reduced(edges),essential=new Set(ess.map(e=>e.source+"\n"+e.target));
  if(!showRedundant)edges=ess;
  const comps=components(nodes,edges).map(c=>layoutComponent(c.nodes,c.edges,essential)).sort((a,b)=>b.height-a.height||b.width-a.width);
  const top=142,pad=34,gap=55;
  let cx=pad,right=0,bottom=top;
  for(const c of comps){
    for(const v of c.all){v.x+=cx;v.y+=top;}
    cx+=c.width+gap;right=Math.max(right,cx-gap);bottom=Math.max(bottom,top+c.height);
  }
  const width=Math.ceil(Math.max(840,right+pad)),height=Math.ceil(bottom+pad);
  const title=mode==="all"?"Definition dependencies":mode==="inheritance"?"Structure inheritance":"Structure and class dependencies";
  const styles=`text{font-family:Arial,sans-serif;fill:#253247}.title{font-size:25px;font-weight:700;letter-spacing:-.3px}.legend{font-size:14px;fill:#526173}.node{cursor:pointer}.card{stroke-width:1.55}.node-label{font:13px ui-monospace,Consolas,monospace;font-weight:600}.node-meta{font-size:11px;fill:#637489}.dependency{fill:none;stroke:#71859c;stroke-width:1.35;opacity:.65;marker-end:url(#arrow)}.redundant{stroke:#94a3b8;opacity:.23;stroke-width:1}.extends{fill:none;stroke:#b94a36;stroke-width:2.7;stroke-dasharray:7 4;marker-end:url(#parent)}.edge{pointer-events:none;stroke-linecap:round;stroke-linejoin:round}.edge.dim{opacity:.12!important}.node.dim .card{fill:#eef0f3;stroke:#a8b0ba}.node.dim .accent{fill:#a8b0ba}.node.dim text{fill:#596674}.active-edge{opacity:1;stroke-width:2.8}.selected .card{stroke:#17273a;stroke-width:3}.match .card{stroke:#d69c0b;stroke-width:3}.node:hover .card{stroke:#17273a;stroke-width:2.8}`;
  let svg=`<svg xmlns="http://www.w3.org/2000/svg" width="${width}" height="${height}" viewBox="0 0 ${width} ${height}" role="img" aria-label="${title}">
  <style>${styles}</style><defs>
  <marker id="arrow" markerWidth="8" markerHeight="8" refX="7" refY="4" orient="auto" markerUnits="userSpaceOnUse"><path d="M1 1L7 4L1 7" fill="none" stroke="#718195" stroke-width="1.25"/></marker>
  <marker id="parent" markerWidth="14" markerHeight="14" refX="12" refY="7" orient="auto" markerUnits="userSpaceOnUse"><path d="M1 1L12 7L1 13Z" fill="#fafbfd" stroke="#b94a36" stroke-width="1.7"/></marker>
  </defs><rect width="100%" height="100%" fill="#fafbfd"/>
  <text x="34" y="39" class="title">${title}</text><text x="34" y="66" class="legend">${nodes.length} nodes · ${edges.length} edges${edges.length!==unfiltered?" (redundant ordinary edges hidden)":""} · arrows point down toward dependents</text>
  <path d="M34 89h42" class="dependency"/><text x="85" y="94" class="legend">definition → user</text><path d="M244 89h42" class="extends"/><text x="295" y="94" class="legend">parent → extension</text><text x="456" y="94" class="legend">${esc(data.status)}</text>
  <path d="M34 115H${width-34}" stroke="#dce4ec" stroke-width="1"/>`;
  const f=n=>Math.round(n*10)/10;
  function route({chain}){
    const a=chain[0],b=chain.at(-1);
    let x=a.x+(a.outPorts.get(chain[1].id)||0),y=a.y+CARD_H/2;
    let d=`M${f(x)},${f(y)}`;
    for(let i=1;i<chain.length;i++){
      const v=chain[i],last=i===chain.length-1;
      const tx=v.x+(last?(b.inPorts.get(chain[i-1].id)||0):0),ty=v.y-CARD_H/2- (last?2:0);
      const mid=(y+ty)/2;
      d+=` C${f(x)},${f(mid)} ${f(tx)},${f(mid)} ${f(tx)},${f(ty)}`;
      if(!last){d+=` L${f(tx)},${f(v.y+CARD_H/2)}`;y=v.y+CARD_H/2;x=tx;}
    }
    return d;
  }
  const paths=comps.flatMap(c=>c.routes).sort((a,b)=>a.weight-b.weight);
  for(const r of paths){
    const e=r.edge,cls=e.kind+(r.weight<1?" redundant":"");
    svg+=`<path class="edge ${cls}" data-source="${esc(e.source)}" data-target="${esc(e.target)}" data-kind="${e.kind}" d="${route(r)}"/>`;
  }
  for(const c of comps)for(const v of c.vertices.values()){
    const n=v.node,x=f(v.x-v.w/2),y=f(v.y-CARD_H/2),w=f(v.w),color=palette[n.module]||"#7c8491";
    const fill=n.kind==="structure"||n.kind==="class"?color+"0d":"#fff";
    svg+=`<g class="node" data-id="${esc(n.id)}" tabindex="0" role="button"><title>${esc(n.id)}\n${esc(n.kind)}${n.file?" · "+esc(n.file)+":"+n.line:""}</title><rect class="card" x="${x}" y="${y}" width="${w}" height="${CARD_H}" rx="8" fill="${fill}" stroke="${color}"/><rect class="accent" x="${x+1}" y="${y+1}" width="5" height="${CARD_H-2}" rx="2" fill="${color}" stroke="none"/>`;
    const base=y+20+(3-v.lines.length)*6;
    v.lines.forEach((l,i)=>svg+=`<text x="${f(v.x)}" y="${base+i*14}" text-anchor="middle" class="node-label">${esc(l)}</text>`);
    svg+=`<text x="${f(v.x)}" y="${y+CARD_H-9}" text-anchor="middle" class="node-meta">${esc(n.kind)} · ${esc(n.module)}</text></g>`;
  }
  return {svg:svg+"</svg>",nodes,edges,width,height,unfiltered,crossings:comps.reduce((s,c)=>s+c.crossings,0)};
}

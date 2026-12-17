"use strict";

// Keep positions fixed when the reader changes between dependencies and citations.
const families = [
  {name:"Divisor degrees", label:"1–3", color:"#75cfed", ch:["1","2","3"],
    at:[213,123,134,87], text:[208,17], pin:{"1.1":[300,163],"2.10":[239,136],"3.2":[208,194]}},
  {name:"Local geometry", label:"4–8", color:"#61e1c7", ch:["4","5","6","7","8"],
    at:[151,360,127,136], text:[139,525], pin:{"7.1":[189,325],"8.3":[269,335],"4.1":[175,405],"5.1":[96,304]}},
  {name:"Collapse & density", label:"9–13", color:"#839ffd", ch:["9","10","11","12","13"],
    at:[356,528,130,100], text:[350,656], pin:{"9.1":[379,479],"9.2":[345,511],"10.1":[321,445],"13.5":[435,540]}},
  {name:"Rigidity & periods", label:"14–17", color:"#bb97fc", ch:["14","15","16","17"],
    at:[642,539,127,89], text:[655,656], pin:{"14.1":[583,515],"15.1":[632,486],"16.1":[665,534],"17.1":[723,496]}},
  {name:"Angular data", label:"18–23", color:"#f09ab8", ch:["18","19","20","21","22","23"],
    at:[852,365,134,126], text:[895,518], pin:{"19.1":[794,371],"20.1":[825,312],"21.1":[780,427],"23.1":[902,390]}},
  {name:"Integral functional", label:"24–25", color:"#f8cd82", ch:["24","25"],
    at:[503,299,124,108], text:[496,182], pin:{"24.2":[560,388],"25.1":[389,313],"25.2":[419,370],"25.3":[480,410],"25.4":[480,349],"25.5":[421,258],"25.6":[542,312],"25.7":[495,248],"25.8":[597,222]}},
  {name:"Threefold pairs", label:"26", color:"#ff9670", ch:["26"],
    at:[799,121,142,86], text:[811,19], pin:{"26.1":[707,149],"26.2":[800,172],"26.11":[784,91]}},
  {name:"Main theorem", label:"", color:"#d3ed99", ch:["0"],
    at:[495,72,94,45], text:[495,19], pin:{A:[495,67]}}
];
const familyOf = ch => families.find(group => group.ch.includes(ch));
const graphWidth = 1010, graphHeight = 675;

function drawMap(canvas, nodes, routes, onPick, dependencies) {
  const svg = canvas.querySelector("svg.star-map");
  const layer = svg.querySelector(".layer");
  const tooltip = canvas.querySelector(".node-tip");
  const status = canvas.querySelector(".zoom-state");
  const points = new Map(), edges = [];
  const all = Object.values(nodes);
  const adj = new Map(all.map(n => [n.id, new Set()]));
  let selected = "", focused = false, hovered = "", focusGroup = null;
  let view = { k:1, x:0, y:0 };
  const clamp = (a,b,x) => Math.max(a, Math.min(b,x));
  const fmt = n => n.toFixed(2);
  const ns = "http://www.w3.org/2000/svg";
  function add(parent, tag, attrs, text) {
    const elem = document.createElementNS(ns, tag);
    for (const [k,v] of Object.entries(attrs)) elem.setAttribute(k,v);
    if (text !== undefined) elem.textContent = text;
    parent.append(elem);
    return elem;
  }
  function connect(a,b,editorial) {
    adj.get(a).add(b);
    adj.get(b).add(a);
    edges.push({a,b,editorial});
  }
  // For the overview, avoid drawing a shortcut on top of an existing path.
  // Selecting a point always shows every recorded input and every consumer.
  const prior=new Map();
  function ancestors(id) {
    if(prior.has(id))return prior.get(id);
    const out=new Set(nodes[id].inputs);
    for(const other of nodes[id].inputs) for(const key of ancestors(other))out.add(key);
    prior.set(id,out);
    return out;
  }
  const layout = new Map(all.map(n=>[n.id,new Set()]));
  for(const n of all)for(const input of n.inputs){
    layout.get(n.id).add(input);
    layout.get(input).add(n.id);
  }
  if(dependencies){
    for(const n of all)for(const input of n.inputs){
      connect(n.id,input,false);
      edges.at(-1).shortcut=n.inputs.some(other=>other!==input && ancestors(other).has(input));
    }
  }else{
    for(const n of all) for(const to of Object.keys(n.uses)) connect(n.id,to,false);
    for(const link of routes) connect(link.first,link.second,true);
  }

  // A repeatable layout. Linked results attract, while local repulsion and
  // the chapter centres keep small lemmas visible and evenly separated.
  for(const family of families) {
    const members = all.filter(n => family.ch.includes(n.ch));
    const [cx,cy,rx,ry] = family.at;
    const group = members.map((n,i) => {
      const pin = family.pin[n.id];
      const t = (i+.33)*2.39996 + cx;
      const d = Math.sqrt((i+.85)/members.length);
      const degree = layout.get(n.id).size;
      const key = ["A","25.7","24.2","1.1","7.1","26.1","26.2"].includes(n.id);
      const size = n.id==="A"?12:key ? (["25.7","26.1"].includes(n.id)?9:7) : Math.min(6.5, 2.6 + Math.sqrt(degree)*.8);
      const p = {id:n.id,x:pin?pin[0]:cx+rx*d*Math.cos(t),y:pin?pin[1]:cy+ry*d*Math.sin(t),
        family,size,key,pin,degree};
      points.set(n.id,p);
      return p;
    });
    for(let step=0;step<120;step++) {
      for(const p of group) {
        if(p.pin) continue;
        let fx=(cx-p.x)*.013,fy=(cy-p.y)*.013;
        for(const q of group) {
          if(p===q) continue;
          const dx=p.x-q.x, dy=p.y-q.y, d=Math.max(.01, Math.hypot(dx,dy));
          const near=layout.get(p.id).has(q.id);
          const min=21+(p.size+q.size)*.6;
          const f=(d<min ? (min-d)*.36 : 0)+420/(d*d+150)-(near?.015:0)*d;
          fx+=dx/d*f; fy+=dy/d*f;
        }
        p.x+=fx*.52; p.y+=fy*.52;
        const radius=Math.hypot((p.x-cx)/rx,(p.y-cy)/ry);
        if(radius>1){p.x=cx+(p.x-cx)/radius; p.y=cy+(p.y-cy)/radius;}
      }
    }
  }

  const defs = svg.querySelector("defs");
  const glows = add(layer,"g",{"pointer-events":"none"});
  const lines = add(layer,"g",{class:"lines","pointer-events":"none"});
  const labels = add(layer,"g",{class:"families"});
  const dots = add(layer,"g",{class:"dots"});
  const numbers = add(layer,"g",{class:"numbers","pointer-events":"none"});
  for(const [i,g] of families.entries()) {
    const grad = add(defs,"radialGradient",{id:"mist"+i});
    add(grad,"stop",{offset:"0%","stop-color":g.color,"stop-opacity":".10"});
    add(grad,"stop",{offset:"100%","stop-color":g.color,"stop-opacity":"0"});
    const [cx,cy,rx,ry]=g.at;
    add(glows,"ellipse",{cx,cy,rx:rx*1.45,ry:ry*1.45,fill:`url(#mist${i})`});
    const label = add(labels,"g",{class:"family",transform:`translate(${g.text.join(" ")})`,
      role:"button",tabindex:"0","aria-label":"Zoom to "+g.name,style:"--tone:"+g.color});
    const t=add(label,"text",{x:0,y:0,"text-anchor":"middle"});
    add(t,"tspan",{class:"family-title"},g.name);
    add(t,"tspan",{class:"family-range",dx:7},g.label);
    const activate=()=>onPick("group-"+i);
    label.addEventListener("click",activate);
    label.addEventListener("keydown",e=>{if(e.key==="Enter" || e.key===" "){e.preventDefault();activate();}});
    label.addEventListener("pointerenter",()=>{if(!touches.size){focusGroup=g;highlight();}});
    label.addEventListener("pointerleave",()=>{focusGroup=null;highlight();});
  }
  for (const [i,e] of edges.entries()) {
    const a=points.get(e.a), b=points.get(e.b);
    const dx=b.x-a.x,dy=b.y-a.y,dist=Math.hypot(dx,dy);
    const same=a.family===b.family;
    const bend=(same?.075:.17)*(i%2?-1:1);
    const cx=(a.x+b.x)/2+dy*bend,cy=(a.y+b.y)/2-dx*bend;
    let paint=a.family.color;
    if(!same) {
      const grad=add(defs,"linearGradient",{id:"edge"+i,x1:a.x,y1:a.y,x2:b.x,y2:b.y,gradientUnits:"userSpaceOnUse"});
      add(grad,"stop",{offset:0,"stop-color":a.family.color});
      add(grad,"stop",{offset:1,"stop-color":b.family.color});
      paint=`url(#edge${i})`;
    }
    const cls=`edge ${e.editorial?"guide":""} ${dist>215?"long":""} ${e.a==="A"?"principal":""}`;
    e.el=add(lines,"path",{class:cls,d:`M${fmt(a.x)},${fmt(a.y)} Q${fmt(cx)},${fmt(cy)} ${fmt(b.x)},${fmt(b.y)}`,
      fill:"none",stroke:paint,"vector-effect":"non-scaling-stroke"});
  }
  let keyboard = "A";
  for(const p of points.values()) {
    const n=nodes[p.id];
    const el=add(dots,"g",{class:"point"+(p.key?" major":""),transform:`translate(${fmt(p.x)} ${fmt(p.y)})`,
      "data-node":p.id,style:"--tone:"+p.family.color,role:"button",tabindex:p.id===keyboard?0:-1,
      "aria-label":`${n.kind} ${p.id} · ${n.title}`});
    p.el=el;
    add(el,"circle",{r:Math.max(13,p.size+5),fill:"transparent"});
    add(el,"circle",{class:"halo",r:p.size+4});
    add(el,"circle",{class:"core",r:p.size});
    if(p.key) add(el,"circle",{class:"hot",r:p.size*.4});
    p.num=add(numbers,"text",{x:p.x,y:p.y+p.size+12,"text-anchor":"middle",class:"node-number"},p.id);
    el.addEventListener("pointerenter",ev=>{if(ev.pointerType!=="touch" && !touches.size) tip(p);});
    el.addEventListener("pointerleave",hideTip);
    el.addEventListener("focus",()=>{if(el.matches(":focus-visible")) tip(p);});
    el.addEventListener("blur",hideTip);
    el.addEventListener("click",()=>{if(!moved) pick(p.id);});
    el.addEventListener("keydown",ev=>{
      if(ev.key==="Enter" || ev.key===" ") {ev.preventDefault();pick(p.id);return;}
      const vec={ArrowLeft:[-1,0], ArrowRight:[1,0], ArrowUp:[0,-1], ArrowDown:[0,1]}[ev.key];
      if(!vec)return;
      ev.preventDefault();
      let best=Infinity, q=null;
      for(const pt of points.values()) {
        const dx=pt.x-p.x,dy=pt.y-p.y,projection=dx*vec[0]+dy*vec[1];
        if(projection<=0) continue;
        const cost=(dx*dx+dy*dy)/projection;
        if(cost<best){best=cost;q=pt;}
      }
      if(q){moveFocus(q.id);ensureVisible(q);q.el.focus({preventScroll:true});}
    });
  }
  function pick(id) {
    hideTip();
    moveFocus(id);
    onPick(id);
  }
  function moveFocus(id) {
    points.get(keyboard).el.setAttribute("tabindex","-1");
    keyboard=id;
    points.get(id).el.setAttribute("tabindex","0");
  }
  function highlight() {
    const active=hovered || selected;
    const nearby=adj.get(active);
    for(const e of edges){
      const hit=e.a===active || e.b===active;
      const belongs=focusGroup && (points.get(e.a).family===focusGroup || points.get(e.b).family===focusGroup);
      e.el.classList.toggle("lit",focusGroup?!!belongs:hit);
      e.el.classList.toggle("dim",focusGroup?!belongs:!!active&&!hit);
      e.el.classList.toggle("hidden-edge", (e.shortcut && !hit) ||
        (focused && selected && e.a!==selected && e.b!==selected));
    }
    for(const p of points.values()) {
      const hit=p.id===active;
      const isNeighbor=nearby?.has(p.id);
      const hide=focused && selected && p.id!==selected && !adj.get(selected).has(p.id);
      p.el.classList.toggle("chosen",p.id===selected);
      p.el.classList.toggle("lit",hit);
      p.el.classList.toggle("dim",focusGroup?p.family!==focusGroup:!!active&&!hit&&!isNeighbor);
      p.el.classList.toggle("low",!!hide);
      p.num.classList.toggle("show",!hide && (hit || isNeighbor || p.key || view.k>1.85));
    }
  }
  function tip(p) {
    hovered=p.id; highlight();
    const n=nodes[p.id], rect=p.el.getBoundingClientRect(), c=canvas.getBoundingClientRect();
    tooltip.hidden=false;
    tooltip.querySelector("span").textContent=`${n.kind} ${n.id} · p. ${n.page}`;
    tooltip.querySelector("strong").textContent=n.title;
    tooltip.style.setProperty("--tone",p.family.color);
    const x=rect.left+rect.width/2-c.left, y=rect.top-c.top;
    tooltip.style.left=clamp(6,c.width-tooltip.offsetWidth-6,x-tooltip.offsetWidth/2)+"px";
    tooltip.style.top=(y>tooltip.offsetHeight+12 ? y-tooltip.offsetHeight-6 : y+rect.height+6)+"px";
  }
  function hideTip(){tooltip.hidden=true;hovered="";highlight();}

  function redraw() {
    const {k}=view;
    view.x=clamp(graphWidth*(1-k)-55,55,view.x);
    view.y=clamp(graphHeight*(1-k)-55,55,view.y);
    layer.setAttribute("transform",`translate(${view.x} ${view.y}) scale(${k})`);
    status.textContent=Math.round(k*100)+"%";
    canvas.querySelector('[data-zoom="out"]').disabled=k<=1.001;
    canvas.querySelector('[data-zoom="in"]').disabled=k>=5.999;
    // Group names describe the overview. Keep the numbers readable as the
    // map grows, without magnifying labels from unrelated chapters.
    labels.style.display=k>1.06?"none":"";
    const scale=k*Math.min(svg.clientWidth/graphWidth,svg.clientHeight/graphHeight);
    const letters=clamp(3.2,Math.max(8.8,20/k),12/Math.max(.25,scale));
    numbers.style.fontSize=letters+"px";
    for(const p of points.values()) p.num.setAttribute("y",p.y+p.size+letters*.88);
  }
  function ensureVisible(p){
    const x=p.x*view.k+view.x, y=p.y*view.k+view.y;
    if(x<20||y<20||x>graphWidth-20||y>graphHeight-20)center(p.x,p.y,view.k);
  }
  function center(x,y,k){
    view={k,x:graphWidth/2-k*x,y:graphHeight/2-k*y};
    redraw();hideTip();
  }
  function zoomGroup(g) {
    focusGroup=null;
    const block=[...points.values()].filter(p=>p.family===g);
    const xs=block.map(p=>p.x),ys=block.map(p=>p.y);
    const x=Math.min(...xs),y=Math.min(...ys);
    const w=Math.max(...xs)-x, h=Math.max(...ys)-y;
    center(x+w/2,y+h/2,Math.min(5,graphWidth/(w+60),graphHeight/(h+55)));
  }
  function coords(x,y) {
    return new DOMPoint(x,y).matrixTransform(svg.getScreenCTM().inverse());
  }
  function zoom(factor,x=graphWidth/2,y=graphHeight/2) {
    const k=clamp(1,6,view.k*factor);
    if(k===1){center(graphWidth/2,graphHeight/2,1);return;}
    view={k,x:x-(x-view.x)*k/view.k,y:y-(y-view.y)*k/view.k};
    redraw();hideTip();
  }

  const touches=new Map();
  let moved=false, last=null,down=null;
  function measure(){
    const [a,b]=[...touches.values()];
    if(!b)return {x:a.x,y:a.y,dist:0};
    return {x:(a.x+b.x)/2,y:(a.y+b.y)/2,dist:Math.hypot(a.x-b.x,a.y-b.y)};
  }
  svg.addEventListener("wheel",ev=>{
    if(ev.ctrlKey||ev.metaKey) return;
    ev.preventDefault();
    const p=coords(ev.clientX,ev.clientY);
    zoom(Math.exp(-clamp(-.38,.38,ev.deltaY*(ev.deltaMode? .04 : .0024))),p.x,p.y);
  },{passive:false});
  svg.addEventListener("pointerdown",ev=>{
    if(ev.button!==0) return;
    if(!touches.size) moved=false;
    touches.set(ev.pointerId,coords(ev.clientX,ev.clientY));
    last=down=measure();
  });
  svg.addEventListener("pointermove",ev=>{
    if(!touches.has(ev.pointerId)) return;
    touches.set(ev.pointerId,coords(ev.clientX,ev.clientY));
    const cur=measure();
    if(!moved&&touches.size===1&&Math.hypot(cur.x-down.x,cur.y-down.y)<4) return;
    if(!moved){
      moved=true; svg.classList.add("panning"); focusGroup=null; hideTip();
    }
    svg.setPointerCapture(ev.pointerId);
    if(cur.dist && last.dist) zoom(cur.dist/last.dist,last.x,last.y);
    view.x+=cur.x-last.x; view.y+=cur.y-last.y; last=cur;redraw();
  });
  function pointerEnd(ev) {
    touches.delete(ev.pointerId);
    if (touches.size) last=measure();
    else svg.classList.remove("panning");
  }
  svg.addEventListener("pointerup",pointerEnd);
  svg.addEventListener("pointercancel",pointerEnd);
  svg.addEventListener("pointerleave",ev=>{if(!svg.hasPointerCapture(ev.pointerId))pointerEnd(ev);});
  svg.addEventListener("click",ev=>{
    if(!moved && !ev.target.closest(".family,.point") && selected)onPick("");
  });
  canvas.querySelectorAll("[data-zoom]").forEach(button=>button.addEventListener("click",()=>{
    const op=button.dataset.zoom;
    if(op==="reset")center(graphWidth/2,graphHeight/2,1);
    else {
      const p=points.get(selected);
      const x=p?p.x*view.k+view.x:graphWidth/2,y=p?p.y*view.k+view.y:graphHeight/2;
      zoom(op==="in"?1.42:1/1.42,x,y);
    }
  }));
  const resize = new ResizeObserver(redraw);
  resize.observe(svg);
  redraw(); highlight();
  return {
    dispose(){resize.disconnect();},
    select(id){
      focused=false;
      selected=id;
      if(id){moveFocus(id);ensureVisible(points.get(id));}
      hideTip();
    },
    isolate(){focused=!focused;highlight();return focused;},
    zoomGroup,
    fit(){center(graphWidth/2,graphHeight/2,1);}
  };
}

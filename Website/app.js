"use strict";
const $ = (selector, root=document) => root.querySelector(selector);
const $$ = (selector, root=document) => [...root.querySelectorAll(selector)];
const data = JSON.parse($("#data").textContent);
const {chapters, nodes, reading, locations}=data;
const main=$("#main"), search=$("#search-dialog"), info=$("#info-dialog");
const all=Object.values(nodes);
const order=data.order;
const consumers=Object.fromEntries(all.map(n=>[n.id,[]]));
for(const n of all) for(const input of n.inputs) consumers[input].push(n.id);
const edgeTotal=all.reduce((sum,n)=>sum+n.inputs.length,0);
let dependencies=true;
const back=Object.fromEntries(all.map(n=>[n.id,{}]));
const related=Object.fromEntries(all.map(n=>[n.id,[]]));
for(const n of all) for(const [id,site] of Object.entries(n.uses)) back[id][n.id]=site;
for(const row of reading){
  related[row.first].push({...row,id:row.second});
  related[row.second].push({...row,id:row.first});
}
const citeTotal=all.reduce((count,n)=>count+Object.keys(n.uses).length,0);
const shapes={
  search:'<circle cx="10.75" cy="10.75" r="6.8"/><path d="m16 16 5 5"/>',
  paper:'<path d="M6 2.5h8L19.5 8v13.5H5V2.5zM14 3v5h5M8.5 12h7M8.5 15.5h5"/>',
  info:'<circle cx="12" cy="12" r="9"/><path d="M12 11v5.5M12 7.5v.1"/>',
  x:'<path d="m6 6 12 12M6 18 18 6"/>',
  plus:'<path d="M5 12h14M12 5v14"/>',minus:'<path d="M5 12h14"/>',
  fit:'<path d="M8 4H4v4m12-4h4v4M4 16v4h4m8 0h4v-4"/><circle cx="12" cy="12" r="3"/>',
  book:'<path d="M2 5q5-2.5 10 0 5-2.5 10 0v15q-5-2.5-10 0-5-2.5-10 0V5Zm10 0v15"/>',
  eye:'<path d="M2 12s4-7 10-7 10 7 10 7-4 7-10 7S2 12 2 12Z"/><circle cx="12" cy="12" r="3"/>',
  link:'<path d="m9 15 6-6m-7 2-2 2a4 4 0 0 0 6 6l2-2m2-4 2-2a4 4 0 0 0-6-6l-2 2"/>',
  toc:'<path d="M8 6h13M8 12h13M8 18h13M3 6h.5M3 12h.5M3 18h.5"/>',
  sun:'<circle cx="12" cy="12" r="4"/><path d="M12 2v2m0 16v2M2 12h2m16 0h2M5 5l1.4 1.4m11.2 11.2L19 19m0-14-1.4 1.4M6.4 17.6 5 19"/>',
  moon:'<path d="M20.5 14A9 9 0 0 1 10 3.5 9 9 0 1 0 20.5 14Z"/>',
  map:'<circle cx="6" cy="7" r="3"/><circle cx="18" cy="5" r="2"/><circle cx="15" cy="18" r="3"/><path d="m9 7 7-1M8 9l5 7m3-1 2-8"/>',
  focus:'<circle cx="12" cy="12" r="7"/><circle cx="12" cy="12" r="2"/><path d="M12 2v3m0 14v3M2 12h3m14 0h3"/>',
};
function icon(name) {
  return `<svg class="glyph" viewBox="0 0 24 24" aria-hidden="true" stroke="currentColor" fill="none" stroke-width="1.75" stroke-linecap="round" stroke-linejoin="round">${shapes[name]}</svg>`;
}
$$("[data-icon]").forEach(el=>el.replaceWith(fragment(icon(el.dataset.icon))));
function fragment(markup) {
  const t=document.createElement("template"); t.innerHTML=markup; return t.content;
}
function esc(t){
  return String(t).replaceAll("&","&amp;").replaceAll("<","&lt;").replaceAll(">","&gt;").replaceAll('"',"&quot;");
}
function texMarkup(tex,displayMode=false){
  return katex.renderToString(tex,{displayMode,throwOnError:true,trust:false,strict:"error"});
}
function math(el,ch) {
  const chapter=chapters[ch];
  for(const slot of $$("[data-m]", el)){
    const [tex,displayMode]=chapter.math[Number(slot.dataset.m)];
    katex.render(tex,slot,{
      displayMode,macros:{...chapter.macros},throwOnError:true,trust:false,strict:"error",output:"htmlAndMathml"
    });
  }
}
function pLink(page, title="p. "+page,cls="small-pdf"){
  return `<a href="${data.pdf}#page=${page}" class="${cls}" target="_blank" rel="noopener" aria-label="Open the PDF at page ${page}">${icon("paper")}${title}</a>`;
}
$("#top-pdf").href=data.pdf;
$("#top-pdf").title=`Main paper · ${data.pages} pages`;
function chapterName(ch) {
  return ch==="0"?"Introduction":ch==="bib"?"References":ch==="review"?"Author’s note":"Section "+ch;
}
const readLink=ch=>"#read/"+chapters[ch].dest;
const repoLink=`<a class="repository" href="${esc(data.repository)}" target="_blank" rel="noreferrer">GitHub repository</a>`;
function authorDetails(){
  const links=data.emails.map(email=>`<a href="mailto:${esc(email)}">${esc(email)}</a>`);
  return `<address class="author-details">
    <strong>${esc(data.author)}</strong>
    <span>${esc(data.affiliation)}</span>
    <div class="author-links">${links.join("")}</div>
  </address>`;
}
const resultLink=id=>"#read/theorem."+id;
const colored=id=>`--tone:${familyOf(nodes[id].ch).color}`;
const badge=id=>`<span class="ref-number" style="${colored(id)}">${id}</span>`;
const rowLink=(id,body="",href="#map/"+id)=>`<a class="ref-row" href="${href}">${badge(id)}<span>${body||nodes[id].title}</span></a>`;
let mode="", chosen="", graph=null, currentChapter="0",currentDest="route";
let readingPosition="route",anchorScroll=null;
let dark=false;
try {dark=localStorage.getItem("mkc:theme")==="dark";}catch{}
function syncTheme(){
  document.body.classList.toggle("paper-dark",dark);
  const button=$('[data-action="theme"]');
  if(button){
    button.innerHTML=icon(dark?"sun":"moon");
    button.title=dark?"Light reading theme":"Dark reading theme";
    button.setAttribute("aria-label",button.title);
  }
}
function introPanel() {
  const root=nodes.A, proof=root.proofs[0];
  // Use the display in Theorem A so the map and the reader show the same cones.
  const slot=$(".display [data-m]",fragment(root.statements));
  const [actions,displayMode]=chapters[root.ch].math[Number(slot.dataset.m)];
  return `<div class="detail-heading">
      <a class="overline main-ref" href="#map/A">Theorem A</a>
      ${pLink(root.page)}
    </div>
    <h2>Threefold pairs</h2>
    <div class="intro-body">
      <p>Let ${texMarkup("(X,\\Delta)")} be a complex projective ${texMarkup("\\mathbb Q")}-factorial klt threefold pair with effective real boundary ${texMarkup("\\Delta")} and ${texMarkup("K_X+\\Delta\\equiv0")}.</p>
      <p>Each action admits a rational polyhedral fundamental domain.</p>
      <div class="cone-actions">
        ${texMarkup(actions,displayMode)}
      </div>
      <p class="math-note">The bar denotes closure of the movable cone. Both intersections use the effective cone itself.</p>
    </div>
    <div class="action-line"><a class="primary" href="${resultLink("A")}">${icon("book")} Theorem A</a><a href="#read/${proof}" class="jump-proof">Proof · p. ${data.pagesAt[proof]}</a></div>
    <div class="subhead">The two inputs</div>
    <div class="quick-path">${root.inputs.map(id=>rowLink(id)).join("")}</div>
    <div class="subhead">Key steps</div>
    <div class="quick-path">${["1.1","24.2","25.6","26.2"].map(id=>rowLink(id)).join("")}</div>`;
}
function nodePanel(n){
  const id=n.id;
  const links=dependencies?
    [["needs","Inputs",n.inputs.length],["used","Used by",consumers[id].length]]:
    [["out","Cites",Object.keys(n.uses).length],["in","Cited by",Object.keys(back[id]).length],
               ["guide","Reading",related[id].length]];
  const first=links.find(v=>v[2])?.[0]||links[0][0];
  return `<div class="detail-heading">
       <div class="overline" style="${colored(id)}">${n.kind} ${id}</div>
       <div class="head-tools">
         <button class="connections-jump" data-action="links" title="Show connections" aria-label="Show connections">${icon("map")} ${links.reduce((s,row)=>s+row[2],0)}</button>
         <button class="icon" data-action="isolate" title="Isolate connections" aria-pressed="false" aria-label="Isolate connections">${icon("focus")}</button>
         <button class="icon" data-action="copy" title="Copy link" aria-label="Copy link">${icon("link")}</button>
         <a class="icon" href="#map" aria-label="Show main statement" title="Show main statement">${icon("x")}</a>
       </div>
    </div>
    <h2>${n.title}</h2>
    <a class="chapter-back" href="${readLink(n.ch)}">${chapterName(n.ch)} · ${chapters[n.ch].title}</a>
    <div class="action-line"><a class="primary" href="${resultLink(id)}">${icon("book")} Read in context</a>${pLink(n.page)}</div>
    <section class="statement" data-result="${n.id}">${n.statements}</section>
    <div class="proof-line">
      ${n.start?`<a href="#read/${n.start}">Argument in §${n.start.slice(n.start.indexOf(".")+1)}</a>`:""}
      ${n.proofs.map((s,i)=>`<a href="#read/${s}">${n.proofs.length>1?"Proof · "+(i+1):n.start?"Conclusion":"Open proof"}</a>`).join("")}
    </div>
    <div class="ref-tabs" role="group" aria-label="Connections">${links.map(([key,label,n])=>`<button data-tab="${key}" aria-pressed="${first===key}">${label} <span>${n}</span></button>`).join("")}</div>
    <div id="relations"></div>`;
}
function renderRefs(id, key) {
  const outgoing=key==="out";
  let rows="";
  $$(".ref-tabs [data-tab]").forEach(btn=>btn.setAttribute("aria-pressed",String(btn.dataset.tab===key)));
  if(key==="needs" || key==="used"){
    const group=key==="needs"?nodes[id].inputs:consumers[id];
    rows=group.map(other=>`<div class="relation">${rowLink(other)}
      <a href="${resultLink(other)}" class="icon" title="Read ${other}" aria-label="Read ${nodes[other].kind} ${other}">${icon("book")}</a></div>`).join("");
  }else if(key==="guide"){
    rows=related[id].map(r=>`<div class="related-row">${rowLink(r.id)}<p>${r.note} <a href="#read/${r.anchor}">Context</a></p></div>`).join("");
  }else{
    const list=outgoing?nodes[id].uses:back[id];
    rows=Object.entries(list).map(([to,[where,target]])=>{
      const explanation=target.startsWith("equation.")?"Equation "+target.slice(9):"Reference";
      return `<div class="relation">${rowLink(to)}<a href="#read/${where}!${target}" class="icon" title="${explanation} in context" aria-label="Locate citation ${id} · ${to}">${icon("eye")}</a></div>`;
    }).join("");
  }
  $("#relations").innerHTML=rows||'<p class="empty">No links in this category. Read the surrounding section for context.</p>';
}
function groupPanel(group) {
  const count=group.ch.reduce((s,ch)=>s+chapters[ch].members.length,0);
  return `<div class="detail-heading">
    <div class="overline" style="--tone:${group.color}">${count} results</div>
    <a class="icon" href="#map" aria-label="Return to overview" title="Return to overview">${icon("x")}</a>
    </div><h2>${group.name}</h2>
    ${group.ch.map(ch=>{
      const part=chapters[ch];
      return `<section class="group-list">
        <a class="section-book" href="${readLink(ch)}">${icon("book")}<span>${chapterName(ch)} · ${part.title}</span></a>
        <div class="quick-path">${part.members.map(id=>rowLink(id)).join("")}</div>
      </section>`;
    }).join("")}`;
}
function renderMap(id,group) {
  if(!graph) {
    main.innerHTML=`<div class="atlas">
      <section class="stage" aria-label="Interactive proof map">
        <div class="map-heading">
          <div class="edition-line"><span>${esc(data.author)}</span><span>${data.pages} pages</span></div>
          <h1>${chapters["0"].title}</h1>
        </div>
        <div class="sky">
          <svg class="star-map" aria-label="${dependencies?"Dependency":"Citation"} map of ${all.length} results" viewBox="0 0 1010 675" xmlns="http://www.w3.org/2000/svg">
            <defs></defs><g class="layer"></g>
          </svg>
          <div class="node-tip" hidden><span></span><strong></strong></div>
          <div class="zoom-controls">
            <button class="icon" data-zoom="out" aria-label="Zoom out">${icon("minus")}</button>
            <button class="zoom-state" data-zoom="reset" aria-label="Reset zoom">100%</button>
            <button class="icon" data-zoom="in" aria-label="Zoom in">${icon("plus")}</button>
            <button class="icon" data-zoom="reset" aria-label="Fit the map" title="Fit the map">${icon("fit")}</button>
          </div>
        </div>
        <div class="legend">
          <div class="networks" role="group" aria-label="Map connections">
            <button data-network="inputs" aria-pressed="${dependencies}">Dependencies</button>
            <button data-network="citations" aria-pressed="${!dependencies}">Citations</button>
          </div>
          <span class="count">${all.length} results</span>
          ${dependencies?'<span class="hint">Select a result to trace its inputs</span>':'<button data-action="about"><i class="dashed"></i>Reading link</button>'}
        </div>
      </section>
      <aside id="details" aria-label="Result details" tabindex="-1"></aside>
    </div>`;
    graph=drawMap($(".sky"), nodes, reading,pick=>go(pick?"#map/"+pick:"#map"),dependencies);
  }
  const node=nodes[id], panel=$("#details");
  panel.innerHTML=node?nodePanel(node):group?groupPanel(group):introPanel();
  graph.select(id);
  if(group)graph.zoomGroup(group);
  else if(!id)graph.fit();
  if(node) {
    math($(".statement"),node.ch);
    renderRefs(id,$(".ref-tabs [aria-pressed=true]").dataset.tab);
  }
  panel.scrollTop=0;
  document.title=(node?node.kind+" "+id+" · "+node.title:group?group.name:"Proof map")+" | Morrison–Kawamata";
  chosen=id;
  if(node && matchMedia("(max-width: 850px)").matches) panel.scrollIntoView({block:"start"});
  if(group && matchMedia("(max-width: 850px)").matches)window.scrollTo(0,0);
}

const numbered = ch => /^[1-9]\d*$/.test(ch);
function toc(ch){
  return order.map(k=>{
    const one=chapters[k];
    const active=ch===k?' aria-current="page"':'';
    if(!numbered(k)){
      const label=k==="0"?"Introduction":one.title;
      return `<h3><a class="toc-chapter"${active} href="${readLink(k)}">${label}</a></h3>`;
    }
    const part=one.part;
    const heading=part?.first===k?
      `<h3><a class="toc-part" href="#read/${part.dest}"><span>Part ${part.number}</span> ${esc(part.title)}</a></h3>`:"";
    const secs=ch===k && one.sections.length ?
      `<div class="toc-sections">${one.sections.map(v=>`<a href="#read/${v.dest}"><span>${v.number}</span>${v.title}</a>`).join("")}</div>`:"";
    return `${heading}<a class="toc-chapter${part?" toc-child":""}"${active} href="${readLink(k)}"><span>${k}.</span>${one.title}</a>${secs}`;
  }).join("");
}
function showCurrentSection(){
  const pane=$("#contents"), current=$(".toc-chapter[aria-current]");
  if(!pane?.clientHeight || !current)return;
  // A hidden mobile contents panel has no dimensions until it is opened.
  const part=chapters[currentChapter].part;
  const heading=part && $(`[href="#read/${part.dest}"]`,pane);
  const fits=heading && current.offsetTop+current.offsetHeight-heading.offsetTop < pane.clientHeight-100;
  const target=fits?heading:current;
  pane.scrollTop=Math.max(0,target.offsetTop-$(".toc-cap",pane).offsetHeight-12);
}
function neighbor(ch,direction){
  if(!ch)return "<span></span>";
  const label=numbered(ch)?direction+" · "+chapterName(ch):direction;
  return `<a href="${readLink(ch)}"><span>${label}</span>${ch==="0"?"Introduction":chapters[ch].title}</a>`;
}
function renderReader(dest,evidence) {
  const ch=locations[dest] || "0", chapter=chapters[ch];
  const fresh=!$("#article")||currentChapter!==ch;
  const previous=order[order.indexOf(ch)-1],next=order[order.indexOf(ch)+1];
  currentChapter=ch;
  currentDest=dest;
  readingPosition=dest;
  $("a[data-nav=read]").href="#read/"+dest;
  if(fresh){
    const part=chapter.part;
    const partLabel=part?`<a class="part-heading" ${part.first===ch?'id="'+part.dest+'"':""} href="#read/${part.dest}"><span>Part ${part.number}.</span> ${esc(part.title)}</a>`:"";
    const heading=numbered(ch)?`<span class="section-title">${ch}. ${chapter.title}</span>`:chapter.title;
    const crumb=chapterName(ch)+(numbered(ch)?` <span>· ${chapter.title}</span>`:"");
    main.innerHTML=`<div class="reader">
      <aside id="contents" aria-label="Contents"><div class="toc-cap"><span>Contents</span>
        <button class="icon" data-action="toc" aria-label="Close contents">${icon("x")}</button></div>
        <nav aria-label="Paper sections">${toc(ch)}</nav>
      </aside>
      <div class="paper">
        <div class="paper-tools">
          <button data-action="toc" class="toc-open" aria-label="Open contents" aria-controls="contents">${icon("toc")}<span>Contents</span></button>
          <span class="crumb">${crumb}</span>
          <span id="page-top"></span>
          <button class="icon" data-action="copy" aria-label="Copy link" title="Copy link">${icon("link")}</button>
          <button class="icon" data-action="theme"></button>
        </div>
        <article id="article" class="prose${ch==="0"?" introduction":""}">
          <header class="chapter-header" id="${chapter.dest}">
            <h1>${partLabel}${heading}</h1>
            ${ch==="0"?`${authorDetails()}
              <div class="author-links resources"><a href="${readLink("review")}">${esc(chapters.review.title)}</a>${repoLink}</div>`:""}
          </header>
          ${chapter.html}
          ${ch==="bib"?authorDetails():""}
          <nav class="prev-next" aria-label="Reading order">
            ${neighbor(previous,"Previous")}
            ${neighbor(next,"Next")}
          </nav>
        </article>
      </div>
    </div>`;
    const article=$("#article");
    for(const section of $$(".result",article)){
      const id=section.id.slice(8), node=nodes[id];
      const proof=node.start||node.proofs[0];
      const line=$(".result-head",section);
      const words=node.start?"Argument":"Proof";
      line.insertAdjacentHTML("beforeend",`<a href="#read/${proof}">${words}</a>${pLink(node.page)}`);
    }
    math(article,ch);
    syncTheme();
    showCurrentSection();
    $(".paper").addEventListener("click",()=>$("#contents").classList.remove("open"));
  }
  const page=data.pagesAt[dest] || chapter.page;
  $("#page-top").innerHTML=pLink(page);
  $("#contents").classList.remove("open");
  $$(".landing,.evidence").forEach(el=>el.classList.remove("landing","evidence"));
  let section=document.getElementById(dest);
  if(!section || !$("#article").contains(section))section=$(".chapter-header");
  if(evidence){
    if(/^passage-\d+$/.test(evidence)){
      const passage=$$("article p,article li[id],article .display")[Number(evidence.slice(8))];
      if(passage){passage.classList.add("evidence");section=passage;}
    }else{
      const link=$$("a.xref",section).find(a=>a.getAttribute("href")==="#read/"+evidence);
      if(link){link.classList.add("evidence");section=link;}
    }
  }
  if(section.classList.contains("anchor"))section=section.closest(".display");
  const isTop=section.matches(".chapter-header,.part-heading");
  if(!isTop && !section.classList.contains("evidence"))section.classList.add("landing");
  const chosenSection=section;
  const position=()=>{
    if(!chosenSection.isConnected || mode!=="read" || currentDest!==dest)return;
    if(isTop)window.scrollTo(0,0);
    else chosenSection.scrollIntoView({block:evidence && chosenSection.offsetHeight<innerHeight*.48?"center":"start",inline:"nearest"});
    // A short final proof may never reach the toolbar. Keep its own printed page
    // until the reader actually scrolls away from the requested destination.
    anchorScroll=window.scrollY;
  };
  position();
  if(fresh)document.fonts.ready.then(position);
  document.title=chapter.title+" | Morrison–Kawamata";
}
// Keep the PDF link and copy action near the visible passage after scrolling.
let readerFrame=0;
window.addEventListener("scroll",()=>{
  if(mode!=="read"||readerFrame)return;
  readerFrame=requestAnimationFrame(()=>{
    readerFrame=0;
    if(mode!=="read" || !$("#article"))return;
    if(window.scrollY===anchorScroll)return;
    anchorScroll=null;
    const top=$(".paper-tools").getBoundingClientRect().bottom+58;
    let candidate=chapters[currentChapter].dest;
    for(const item of $$("#article [id]")){
      if(!data.pagesAt[item.id])continue;
      if(item.getBoundingClientRect().top>top)break;
      candidate=item.id;
    }
    if(readingPosition!==candidate){
      readingPosition=candidate;
      $("#page-top").innerHTML=pLink(data.pagesAt[candidate]);
      $("a[data-nav=read]").href="#read/"+candidate;
    }
  });
},{passive:true});
function renderIndex(){
  main.innerHTML=`<article class="library">
     <div class="edition-line"><span>Result index</span><span>${all.length} entries</span></div>
     <h1>Theorems, propositions, lemmas and corollaries</h1>
     <p class="lede">Open a result to read the statement and proof, or select Map to trace its inputs.</p>
     <div class="filters">
       <label class="field">${icon("search")}<input type="search" id="index-filter" placeholder="Number or title" aria-label="Number or title"></label>
       <select id="family-filter" aria-label="Section group"><option value="">All section groups</option>
          ${families.map((g,i)=>`<option value="${i}">${g.name}</option>`).join("")}
       </select>
       <select id="kind-filter" aria-label="Type"><option value="">All types</option>
         ${["Theorem","Proposition","Lemma","Corollary"].map(k=>`<option>${k}</option>`).join("")}
       </select>
       <span id="total" aria-live="polite"></span>
     </div>
     <div id="list"></div>
   </article>`;
  const filter=()=>{
    const group=$("#family-filter").value, kind=$("#kind-filter").value, q=fold($("#index-filter").value);
    const shown=all.filter(n=>(group==="" || families[group].ch.includes(n.ch))&&(!kind||kind===n.kind)&&
      fold(n.kind+" "+n.id+" "+n.title+" "+n.key).includes(q));
    $("#total").textContent=shown.length+" of "+all.length;
    let last="";
    $("#list").innerHTML=shown.map(n=>{
      let title="";
      if(last!==n.ch){
        last=n.ch;
        title=`<h2><a href="${readLink(n.ch)}">${chapterName(n.ch)} · ${chapters[n.ch].title}</a></h2>`;
      }
      return title+`<div class="index-item" style="${colored(n.id)}">
        <a class="item-title" href="${resultLink(n.id)}"><span>${n.kind} ${n.id}</span><strong>${n.title}</strong></a>
        <a class="item-map" href="#map/${n.id}" aria-label="Map of ${n.id}">${icon("map")}<span>Map</span></a>
        ${pLink(n.page)}
      </div>`;
    }).join("")||'<p class="empty">No matching results. Try a shorter title or another group.</p>';
  };
  $(".filters").addEventListener("input",filter); filter();
  document.title="Result index | Morrison–Kawamata";
}
function fold(text){
  return text.toLowerCase().normalize("NFKD").replace(/[\u0300-\u036f]/g,"").replace(/[–—-]/g," ").replace(/\s+/g," ").trim();
}
let corpus=null;
function searchCorpus(){
  if(corpus) return corpus;
  const output=[];
  const add=(text,category,href,key="")=>output.push({text,category,href,key:fold(key),full:fold(text)});
  add(data.author+" · "+data.affiliation,"Author",readLink("0"),[data.author,...data.emails].join(" "));
  for(const n of all) add(n.title,n.kind+" "+n.id,"#map/"+n.id,n.kind+" "+n.id+" "+n.key+" "+n.title);
  for(const ch of order){
    const v=chapters[ch];
    if(v.part?.first===ch)add(v.part.title,"Part "+v.part.number,"#read/"+v.part.dest,"Part "+v.part.number+" "+v.part.title);
    add(v.title,chapterName(ch),readLink(ch),chapterName(ch)+" "+v.title);
    for(const s of v.sections)add(s.title,"§ "+s.number,"#read/"+s.dest,s.number+" "+s.title);
  }
  for(const ch of order){
    const chapter=chapters[ch];
    const part=fragment(chapter.html);
    let dest=chapter.dest, passage=0;
    for(const element of part.querySelectorAll("h2,h3[id],h4[id],section,p,li[id],.display")){
      if(element.matches("h2[id],h3[id],h4[id]"))dest=element.id;
      if(!element.matches("p,li[id],.display"))continue;
      for(const m of $$("[data-m]",element)){
        m.textContent=chapter.math[Number(m.dataset.m)][0].replaceAll("\\","").replace(/[{}]/g,"");
      }
      const text=element.textContent.replace(/\s+/g," ").trim();
      const ref=element.closest("section[id]")?.id || element.id || dest;
      const type=ref.startsWith("theorem.")?"Statement "+ref.slice(8):ref.startsWith("proof.")?"Proof · "+chapterName(ch):chapterName(ch);
      if(text.length>3)add(text,type,"#read/"+ref+"!passage-"+passage);
      passage++;
    }
  }
  corpus=output;
  return corpus;
}
function showSearch(){
  const input=$("#query"); input.value="";
  search.showModal(); input.focus();listMatches();
}
function listMatches(){
  const query=fold($("#query").value);
  const out=$("#search-output");
  const featured=["A","25.7","26.1","24.2","1.1"];
  if(!query) {
    out.innerHTML=`<div class="subhead">Start with these results</div>${featured.map(id=>rowLink(id)).join("")}
      <div class="search-hint">Search by number, part, section, title or a phrase in the proof.</div>`;
    return;
  }
  const matches=[];
  for(const entry of searchCorpus()){
    const exact=entry.key && fold(entry.category).split(" ").at(-1)===query;
    let rank=exact?0:entry.key.includes(query)?1:entry.full.includes(query)?2:3;
    if(rank<3)matches.push({...entry,rank});
  }
  matches.sort((a,b)=>a.rank-b.rank);
  const seen=new Set();
  const result=matches.filter(x=>!seen.has(x.href)&&seen.add(x.href));
  out.innerHTML=`<div class="subhead" aria-live="polite">${result.length?result.length+(result.length===1?" location":" locations"):"No matches"}</div>`+
    result.slice(0,70).map(x=>{
      const pos=Math.max(0,x.full.indexOf(query)-42);
      const snippet=x.text.length<140?x.text:(pos?"…":"")+x.text.slice(pos,pos+135)+(pos+135<x.text.length?"…":"");
      return `<a class="match" href="${x.href}"><span>${esc(x.category)}</span><strong>${esc(snippet)}</strong></a>`;
    }).join("")+(result.length>70?'<div class="search-hint">Showing the first 70 locations. Refine the phrase to narrow the results.</div>':"");
  out.scrollTop=0;
}
$("#query").addEventListener("input",listMatches);
search.addEventListener("keydown",event=>{
  const links=$$("#search-output a");
  if(!links.length)return;
  if(event.key==="Enter" && event.target===$("#query")){event.preventDefault();links[0].click();}
  if(event.key==="ArrowDown" || event.key==="ArrowUp"){
    event.preventDefault();
    const index=links.indexOf(event.target)+(event.key==="ArrowDown"?1:-1);
    (index<0?$("#query"):links[Math.min(index,links.length-1)]).focus();
  }
});
function about(){
  info.innerHTML=`<div class="detail-heading"><div class="overline">Reader guide</div><button class="icon" data-action="close" aria-label="Close"><span>${icon("x")}</span></button></div>
    <h2 id="info-title">Exploring the proof</h2>
    <p>Begin with <a href="#map/A">Theorem A</a>. Its proof combines the smooth case in <a href="#map/25.7">Theorem 25.7</a> with the reduction to pairs in <a href="#map/26.1">Theorem 26.1</a>.</p>
    <h3>Two ways to read the map</h3>
    <p><b>Dependencies</b> shows the recorded proof structure. Each result links to the nearest numbered inputs, including those reached through unnumbered arguments. The overview hides shortcuts along longer paths. Select a result to see all of its inputs and uses among the ${edgeTotal} recorded links. These links describe the argument and do not certify its validity.</p>
    <p><b>Citations</b> shows ${citeTotal} links from statements and proof blocks. Select the eye icon to find a citation in the text. A reference can concern a hypothesis or a shared proof. Dashed curves indicate ${reading.length} additional reading links.</p>
    <p>Colours group related sections. Select a group name to zoom in. Use the wheel or pinch to zoom and drag to pan.</p>
    <h3>The paper</h3>
    <p><a href="${readLink("0")}">${esc(data.author)}</a> · <a href="${readLink("review")}">${esc(chapters.review.title)}</a> · ${repoLink}</p>
    <p>Section 1 sets out the three hypotheses. Parts I–VII treat smooth threefolds. Part VIII extends the result to klt pairs. The reader follows the eight parts of the paper. The map groups results by topic.</p>
    <p>Keep <code>${data.pdf}</code> with this page to open the PDF at each printed statement and proof.</p>
    <p>Use <kbd>/</kbd> or <kbd>⌘ / Ctrl K</kbd> to search, and <kbd>Esc</kbd> to close a panel. All text and mathematics are local. Only external links require the internet.</p>
    <details><summary>Edition and software credits</summary>
      <p>PDF · ${data.pages} pages<br>SHA-256 <code>${data.sha256}</code></p>
      <p>Typeset with KaTeX. Interface and text use Inter and Source Serif 4.</p>
      ${Object.entries(data.licenses).map(([k,v])=>`<details><summary>${k}</summary><pre>${esc(v)}</pre></details>`).join("")}
    </details>`;
  info.showModal();
}
let timer;
function notify(text){
  const el=$("#message");el.textContent=text;el.classList.add("on");
  clearTimeout(timer);timer=setTimeout(()=>el.classList.remove("on"),2200);
}
async function copyLink(){
  const url=mode==="read" && readingPosition!==currentDest ? location.href.split("#")[0]+"#read/"+readingPosition : location.href;
  try {
    await navigator.clipboard.writeText(url);
    notify("Link copied");
  } catch {
    const el=document.createElement("textarea");el.value=url;
    el.setAttribute("readonly","");el.className="temp";document.body.append(el);el.select();
    const ok=document.execCommand("copy");el.remove();
    if(ok)notify("Link copied"); else window.prompt("Copy this local link",url);
  }
}
function go(hash) {
  if(location.hash===hash)route();else location.hash=hash;
}
document.addEventListener("click",ev=>{
  const link=ev.target.closest("a[href]");
  if(link){
    const hash=link.getAttribute("href");
    if(hash==="#main"){ev.preventDefault();main.focus();return;}
    if(hash.startsWith("#")){
      ev.preventDefault();
      if(link.hasAttribute("data-dependency-map"))dependencies=true;
      if(link.closest("dialog"))link.closest("dialog").close();
      go(hash);return;
    }
  }
  const btn=ev.target.closest("button");
  if(!btn)return;
  if(btn.dataset.tab && chosen)renderRefs(chosen,btn.dataset.tab);
  if(btn.dataset.network){
    const next=btn.dataset.network==="inputs";
    if(dependencies!==next){
      dependencies=next;
      graph?.dispose();graph=null;
      route();
      $(".networks [aria-pressed=true]").focus({preventScroll:true});
    }
    return;
  }
  switch(btn.dataset.action){
    case "about":about();break;
    case "close":btn.closest("dialog")?.close();break;
    case "search":showSearch();break;
    case "theme":dark=!dark;syncTheme();try{localStorage.setItem("mkc:theme",dark?"dark":"light");}catch{}break;
    case "copy":copyLink();break;
    case "links":$(".ref-tabs")?.scrollIntoView({block:"start"});break;
    case "isolate":btn.setAttribute("aria-pressed",String(graph.isolate()));break;
    case "toc":
      if($("#contents")?.classList.toggle("open"))showCurrentSection();
      break;
  }
});
for(const dlg of [search,info])dlg.addEventListener("click",event=>{
  if(event.target!==dlg)return;
  const r=dlg.getBoundingClientRect();
  if(event.clientX<r.left||event.clientX>r.right||event.clientY<r.top||event.clientY>r.bottom)dlg.close();
});
document.addEventListener("keydown",event=>{
  if(search.open||info.open)return;
  if(event.key==="Escape"){
    if(mode==="map" && chosen)go("#map");
    else $("#contents")?.classList.remove("open");
    return;
  }
  if(event.target.closest("input,select,textarea"))return;
  if(event.key==="/"||((event.metaKey||event.ctrlKey)&&event.key.toLowerCase()==="k")){
    event.preventDefault();showSearch();
  }
});
function route(){
  let [kind,anchor=""]=location.hash.slice(1).split("/");
  const [dest,evidence]=anchor.split("!");
  const prior=mode;
  mode=["read","index","map"].includes(kind)?kind:"map";
  if(mode!=="map"){graph?.dispose();graph=null;chosen="";}
  document.body.dataset.mode=mode;
  $$("[data-nav]").forEach(el=>{
    if(el.dataset.nav===mode)el.setAttribute("aria-current","page");else el.removeAttribute("aria-current");
  });
  if(mode!=="read" && (mode!==prior || mode!=="map" || !dest))window.scrollTo(0,0);
  if(mode==="read")renderReader(Object.hasOwn(locations,dest)?dest:"route",evidence);
  if(mode==="map")renderMap(Object.hasOwn(nodes,dest)?dest:"",/^group-[0-7]$/.test(dest)?families[Number(dest.slice(-1))]:null);
  if(mode==="index")renderIndex();
}
if("scrollRestoration" in history)history.scrollRestoration="manual";
window.addEventListener("hashchange",route);
syncTheme();
route();

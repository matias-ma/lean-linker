const $ = id => document.getElementById(id);
const pages = $('pages');
const escapeText = s => String(s).replace(/[&<>"]/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}[c]));
const code = s => escapeText(s).replace(/\b(theorem|def|abbrev|Prop|fun|let|by|have)\b/g,'<span class="kw">$1</span>');
let labels = {};
let model, selected=0, tickets={}, activeDef=null;
function verifyLabel(link){
  return link.groupSize>1?'Verify '+link.groupSize+' results':'Verify '+link.caption;
}
function ticketHTML(k, action="Replay") {
  const t=tickets[k] || {state:"unrun"};
  const related=model.links.find(l=>l.label===model.checks[k]?.claim);
  const jump=related && related!==model.links[selected] ? ' · <a href="#'+encodeURIComponent(related.label)+'" data-claim="'+escapeText(related.label)+'">'+escapeText(related.caption)+' ↗</a>' : '';
  return '<div class="ticket"><button data-run="'+escapeText(k)+'" '+(t.state==="running"?"disabled":"")+'>'+ (t.state==="running"?"Running…":"▷ "+escapeText(action))+'</button><strong>'+escapeText(labels[k][0])+'</strong><small>'+escapeText(labels[k][1])+jump+'</small><details><summary>'+escapeText(t.state)+(t.started?" · "+new Date(t.started*1000).toLocaleString():"")+'</summary><pre>'+escapeText([t.command,t.state==="running"?"In progress":t.seconds!=null?t.seconds+" seconds":"",t.digest?"Input SHA-256 "+t.digest:"",t.output].filter(Boolean).join("\n"))+'</pre></details></div>';
}
function definition(d) {
  const obj=model.definitions[d];
  return (obj.tex?typeset(obj.tex):'')+'<div class="code"><div class="file">'+escapeText(obj.file)+'</div><pre>'+code(obj.code)+'</pre></div>';
}
function draw() {
  const l=model.links[selected];
  const conditional=l.checks.length>0;
  const finite=/^(?:abbrev|def) /.test(l.statement);
  const key="result-"+l.name;
  const ticket=tickets[key];
  const lean=ticket?.digest && ticket.digest!==l.digest ? "source changed · reload reader" : ticket?.state;
  const qualified=[model.namespace,l.name].filter(Boolean).join('.');
  const ax=ticket?.axioms?.[qualified];
  const extra=ax?.filter(a=>!['propext','Classical.choice','Quot.sound'].includes(a));
  const projectPassed=tickets.lean?.state==="passed" && tickets.lean.digest===model.leanDigest;
  const badge=lean==="passed"?(finite?"✓ Declaration compiled":extra?.length?"Compiled with additional axioms":conditional?"✓ Compiled with hypotheses":(ax?"✓ Lean verified":"✓ Lean compiled")):lean==="unrun"||!lean?(projectPassed?"Project built · result check available":"Result check available"):"Result check · "+lean;
  $("project-ticket").innerHTML=ticketHTML('lean',model.audit?'Build and audit project':'Build Lean project');
  if(Object.hasOwn(model.catalog,l.name)){
    libraryView(l,badge,ax,lean,key);
    return;
  }
  $("info").innerHTML='<div class="eyebrow">'+escapeText(l.caption)+' / page '+l.page+'</div><h1>'+escapeText(l.title)+'</h1><div class="badge">'+badge+'</div>'+
    englishPanel(l)+'<p class="note">'+escapeText(l.note)+'</p>'+
    (l.definitions.length?'<h3>Definitions in scope</h3>':'')+l.definitions.map(d=>'<button class="chip" data-def="'+d+'" aria-pressed="'+(d===activeDef)+'">'+d+'</button>').join('')+(activeDef?definition(activeDef):'')+
    ticketHTML(key,verifyLabel(l))+'<h3>Lean statement</h3><div class="code"><div class="file">'+escapeText(l.source)+' · line '+l.line+'</div><pre>'+code(l.statement)+'</pre></div>'+
    (ax && lean==='passed'?'<details><summary>Lean axioms · '+ax.length+'</summary><pre>'+escapeText(ax.join('\n')||'None')+'</pre></details>':'')+
    (l.proof?'<details><summary>Proof term</summary><pre>'+code(l.proof)+'</pre>'+l.steps.map(n=>'<details><summary>'+escapeText(n)+'</summary>'+(model.proofs[n].tex?typeset(model.proofs[n].tex):'')+'<div class="file">'+escapeText(model.proofs[n].file)+'</div><pre>'+code(model.proofs[n].code)+'</pre></details>').join('')+'</details>':'')+
    (conditional?'<h3>Computational inputs</h3>'+l.checks.map(k=>ticketHTML(k)).join(''):'');
  const copy=$('copy-tex');
  if(copy)copy.onclick=()=>copyText(copy,l.tex);
}
function choose(i,jump=true) {
  trail=[];
  selected=i;
  const l=model.links[i];
  activeDef=/^(?:abbrev|def) /.test(l.statement)?l.definitions[0]:null;
  $("jump").value=i;
  $("position").textContent=(i+1)+" / "+model.links.length;
  $("prev").disabled=i===0;
  $("next").disabled=i===model.links.length-1;
  document.querySelector(".hot.active")?.classList.remove("active");
  const anchor=$("link-"+i);
  anchor.classList.add("active");
  if(jump) anchor.scrollIntoView({block:"center"});
  history.replaceState(null,"","#"+encodeURI(l.label));
  draw();
  $("info").scrollTop=0;
}
async function poll(){
  const response=await fetch("/tickets");
  if(!response.ok)throw Error("Could not read tickets");
  const next=await response.json();
  if(next.error)throw Error(next.error);
  if(JSON.stringify(tickets)!==JSON.stringify(next)){
    const open=[...$("info").querySelectorAll("details")].map(d=>d.open);
    tickets=next;draw();
    $("info").querySelectorAll("details").forEach((d,i)=>d.open=!!open[i]);
  }
}
$("project-check").onclick=()=>$("project-dialog").showModal();
document.addEventListener("click",async e=>{
  if(e.target.dataset.claim){
    e.preventDefault();
    choose(model.links.findIndex(l=>l.label===e.target.dataset.claim));
    return;
  }
  const k=e.target.dataset.run,d=e.target.dataset.def;
  if(d){activeDef=d===activeDef?null:d;draw();return}
  if(k){
    e.target.disabled=true;
    try{
      const r=await fetch("/replay/"+encodeURIComponent(k),{method:"POST"});
      if(!r.ok && r.status!==409)throw Error("Replay request failed ("+r.status+")");
      await poll();
    }catch(err){alert(err.message);e.target.disabled=false}
  }
});
async function init(){
  $("info").textContent="Loading the paper and Lean declarations…";
  model=await (await fetch("/model")).json();
  if(model.error)throw Error(model.error);
  labels=Object.fromEntries(Object.entries(model.checks).map(([key,c])=>[key,[c.name,c.description]]));
  labels.lean=["Whole Lean project",model.toolchain+(model.audit?" · build and run "+model.audit:" · lake build")];
  for(const l of model.links){
    labels["result-"+l.name]=[l.name,"Build the project and check the linked declarations in "+l.source+" with Lean."];
  }
  document.querySelector(".path").textContent="/ "+model.slug;
  for(let n=1;n<=model.pages;n++){
    const page=document.createElement("div");
    page.className="sheet";page.id="page-"+n;
    const image=document.createElement('img');
    image.loading=n===1?'eager':'lazy';
    image.alt='Manuscript page '+n;
    image.src='/pages/'+n;
    page.append(image);
    const layer=model.layers[n-1];
    page.style.aspectRatio=layer.aspect;
    const height=1000/layer.aspect;
    const lines=layer.lines.map(([x,y,w,h,text])=>
      '<text x="'+(x*1000)+'" y="'+((y+h*.85)*height)+'" font-size="'+(h*height)+'" textLength="'+(w*1000)+'" lengthAdjust="spacingAndGlyphs">'+escapeText(text)+'</text>'
    ).join(' ');
    page.insertAdjacentHTML('beforeend','<svg class="text-layer" viewBox="0 0 1000 '+height+'" xmlns="http://www.w3.org/2000/svg">'+lines+'</svg>');
    pages.append(page);
  }
  model.links.forEach((l,i)=>{
    const b=document.createElement("button");
    b.className="hot";b.id="link-"+i;b.style.top=(l.y*100-.4)+"%";
    b.title=b.ariaLabel=l.caption+" · "+l.title;b.onclick=()=>choose(i,false);
    $("page-"+l.page).append(b);
    $("jump").add(new Option(l.caption+" · "+l.title,i));
  });
  $("jump").onchange=e=>choose(Number(e.target.value));
  $("prev").onclick=()=>choose(selected-1);
  $("next").onclick=()=>choose(selected+1);
  pages.onscroll=pageNumber;
  const i=model.links.findIndex(l=>"#"+encodeURI(l.label)===location.hash);
  choose(Math.max(i,0),i>=0);pageNumber();
  await poll();setInterval(()=>poll().catch(console.error),3500);
}
init().catch(e=>$("info").textContent=e.message);
const main=document.querySelector('main');
main.classList.toggle('reversed',localStorage.getItem('manuscriptSide')!=='left');
$('swap').onclick=()=>localStorage.setItem('manuscriptSide',main.classList.toggle('reversed')?'right':'left');

let zoom=100;

function sheetAt(y){
  return Array.from(pages.children).find(el=>el.getBoundingClientRect().bottom>=y) || pages.lastElementChild;
}
function pageNumber(){
  const sheet=sheetAt(pages.getBoundingClientRect().top+pages.clientHeight*0.4);
  $('pagecount').textContent=(sheet?.id.slice(5)||1)+' / '+model.pages;
}

// Track a point on one sheet, since the gaps between pages don't scale.
function paperAnchor(x,y){
  const rect=pages.getBoundingClientRect();
  x??=rect.left+rect.width/2;
  y??=rect.top+rect.height*0.4;
  const sheet=sheetAt(y);
  if(!sheet)return null;
  const bounds=sheet.getBoundingClientRect();
  return {sheet,x,y,rx:(x-bounds.left)/bounds.width,ry:(y-bounds.top)/bounds.height,top:pages.scrollTop===0};
}
function setZoom(value,anchor){
  if(!anchor || !Number.isFinite(value))return;
  const next=Math.min(400,Math.max(50,value));
  if(next===zoom)return;
  zoom=next;
  pages.style.setProperty('--page-width',zoom+'%');
  $('zoom').textContent=Math.round(zoom)+'%';
  const bounds=anchor.sheet.getBoundingClientRect();
  pages.scrollLeft=Math.round(pages.scrollLeft+bounds.left+anchor.rx*bounds.width-anchor.x);
  pages.scrollTop=Math.round(pages.scrollTop+bounds.top+anchor.ry*bounds.height-anchor.y);
  pageNumber();
}
$('zoom').onclick=()=>{
  const next=[100,125,150].find(level=>level>Math.round(zoom));
  setZoom(next||100,paperAnchor());
};

// macOS WebKit reports scale relative to the start of the pinch.
let pinch=null;
pages.addEventListener('gesturestart',e=>{
  e.preventDefault();
  pinch={zoom,anchor:paperAnchor(e.clientX,e.clientY)};
  setZoom(zoom*e.scale,pinch.anchor);
});
pages.addEventListener('gesturechange',e=>{
  if(!pinch)return;
  e.preventDefault();
  setZoom(pinch.zoom*e.scale,pinch.anchor);
});
pages.addEventListener('gestureend',()=>{pinch=null});

// Touchscreen browsers without WebKit gestures expose the two fingers directly.
if(!('GestureEvent' in window)){
  const distance=(a,b)=>Math.hypot(a.clientX-b.clientX,a.clientY-b.clientY);
  pages.addEventListener('touchstart',e=>{
    pinch=null;
    if(e.touches.length!==2)return;
    const [a,b]=e.touches;
    if(!pages.contains(a.target)||!pages.contains(b.target))return;
    e.preventDefault();
    const anchor=paperAnchor((a.clientX+b.clientX)/2,(a.clientY+b.clientY)/2);
    pinch={zoom,anchor,distance:distance(a,b)};
  },{passive:false});
  pages.addEventListener('touchmove',e=>{
    if(!pinch || e.touches.length!==2)return;
    e.preventDefault();
    setZoom(pinch.zoom*distance(...e.touches)/pinch.distance,pinch.anchor);
  },{passive:false});
  pages.addEventListener('touchend',()=>{pinch=null});
  pages.addEventListener('touchcancel',()=>{pinch=null});
}

// Chromium and Firefox deliver trackpad pinches as Ctrl+wheel.
pages.addEventListener('wheel',e=>{
  if(!e.ctrlKey)return;
  e.preventDefault();
  const delta=e.deltaY*(e.deltaMode===1?16:1);
  setZoom(zoom*Math.exp(-delta/100),paperAnchor(e.clientX,e.clientY));
},{passive:false});

// The stored fraction always belongs to the manuscript, even after swapping sides.
const divider=$('divider');
const stacked=matchMedia('(max-width:760px)');
let drag=null;
function splitLayout(){
  const vertical=!stacked.matches;
  const box=main.getBoundingClientRect();
  const size=vertical?box.width:box.height;
  const reversed=vertical&&main.classList.contains('reversed');
  const key=vertical?'manuscriptWidth':'manuscriptHeight';
  const initial=vertical?0.55:0.42;
  const fraction=Number(localStorage.getItem(key))||initial;
  const min=Math.min((vertical?290:125)/size,0.45);
  return {vertical,box,size,reversed,key,initial,min,fraction};
}

function resizePanes(layout,fraction,anchor){
  const {vertical,reversed,min}=layout;
  const width=Math.max(min,Math.min(1-min,fraction));
  const first=reversed?1-width:width;
  main.style.setProperty('--first-pane',first*100+'%');
  divider.setAttribute('aria-orientation',vertical?'vertical':'horizontal');
  divider.setAttribute('aria-valuemin',Math.round(100*min));
  divider.setAttribute('aria-valuemax',Math.round(100*(1-min)));
  divider.setAttribute('aria-valuenow',Math.round(100*first));
  divider.setAttribute('aria-valuetext',Math.round(100*width)+'% manuscript');
  if(anchor){
    const box=pages.getBoundingClientRect(),sheet=anchor.sheet.getBoundingClientRect();
    if(anchor.top)pages.scrollTop=0;
    else pages.scrollTop+=sheet.top+anchor.ry*sheet.height-box.top-box.height*0.4;
  }
  return width;
}
function restorePanes(){
  const layout=splitLayout();
  resizePanes(layout,layout.fraction,paperAnchor());
}
function resetPanes(){
  localStorage.removeItem(splitLayout().key);
  restorePanes();
}
divider.onpointerdown=e=>{
  if(e.button!==0||!e.isPrimary||drag)return;
  const layout=splitLayout();
  const line=divider.getBoundingClientRect();
  const offset=layout.vertical?e.clientX-line.left-line.width/2:e.clientY-line.top-line.height/2;
  drag={layout,offset,anchor:paperAnchor(),id:e.pointerId};
  divider.setPointerCapture(e.pointerId);
  main.classList.add('resizing');
};
divider.onpointermove=e=>{
  if(!drag||drag.id!==e.pointerId)return;
  const {layout,offset,anchor}=drag;
  const {vertical,box,size,reversed}=layout;
  const first=((vertical?e.clientX-box.left:e.clientY-box.top)-offset)/size;
  drag.value=resizePanes(layout,reversed?1-first:first,anchor);
};
divider.onlostpointercapture=()=>{
  if(drag?.value!=null)localStorage.setItem(drag.layout.key,drag.value);
  main.classList.remove('resizing');
  drag=null;
};
divider.ondblclick=resetPanes;
divider.onkeydown=e=>{
  const layout=splitLayout();
  const {vertical,reversed,size,key}=layout;
  const keys=vertical?['ArrowLeft','ArrowRight']:['ArrowUp','ArrowDown'];
  if(e.key==='Enter'){resetPanes();return}
  if(!keys.includes(e.key)&&!['Home','End'].includes(e.key))return;
  e.preventDefault();
  const step=e.shiftKey?40:10;
  const line=divider.getBoundingClientRect();
  const left=vertical?line.left+line.width/2-layout.box.left:line.top+line.height/2-layout.box.top;
  const first=e.key==='Home'?0:e.key==='End'?1:(left+(e.key===keys[0]?-step:step))/size;
  localStorage.setItem(key,resizePanes(layout,reversed?1-first:first,paperAnchor()));
};
window.addEventListener('resize',restorePanes);
$('swap').addEventListener('click',restorePanes);
restorePanes();

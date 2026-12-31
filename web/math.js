// TeX fragments are plain text plus \(inline\) and \[display\] mathematics.
// Only local declaration identifiers may be turned into interactive spans.
let trail=[];
function typeset(tex, targets={}) {
  const pieces=tex.split(/(\\\[[\s\S]*?\\\]|\\\([\s\S]*?\\\))/g);
  return '<div class="reading">'+pieces.map((part,i)=>{
    if(i%2===0) return escapeText(part).replace(/\n\s*\n/g,'<span class="paragraph"></span>').replace(/\n/g,' ');
    const display=part.startsWith('\\[');
    const math=part.slice(2,-2).replace(/\\(?:(?:texttt|operatorname|mathit)\{([^{}]+)\}|([A-Za-z]+)(?=\())/g,(whole,word,symbol)=>{
      const name=(word||symbol).replace(/\\_/g,'_');
      const id=Object.hasOwn(targets,name)?targets[name]:'';
      if(!id||!/^[\p{L}\p{N}._'@]+$/u.test(id))return whole;
      return '\\htmlData{decl='+id+'}{'+whole+'}';
    });
    try {
      const html=katex.renderToString(math,{displayMode:display,throwOnError:true,
        trust:ctx=>ctx.command==='\\htmlData' && Object.keys(ctx.attributes).every(k=>k==='data-decl'),
        strict:code=>code==='htmlExtension'?'ignore':'warn'});
      return '<span class="'+(display?'display':'inline')+'">'+html+'</span>';
    } catch(err) {
      return '<code class="math-error" title="'+escapeText(err.message)+'">'+escapeText(part)+'</code>';
    }
  }).join('')+'</div>';
}
function activeKey(){return trail.at(-1)?.key||model.links[selected].name}
function chip(key){
  const item=model.catalog[key];
  return '<button type="button" data-decl="'+escapeText(key)+'" class="chip" title="'+escapeText(item.file+' · '+item.line)+'">'+escapeText(item.name)+'</button>';
}
function linkedCode(s,item){
  const known={};
  for(const n of item.refs){
    const name=model.catalog[n].name;
    known[name]=n;
    known[model.namespace+'.'+name]=n;
    const last=name.split('.').at(-1);
    if(!Object.hasOwn(known,last))known[last]=n;
    else if(known[last]!==n)known[last]=null;
  }
  // A declaration inside Paper can have the same basename as its construction.
  delete known[item.name.split('.').at(-1)];
  return s.split(/([\p{L}_][\p{L}\p{N}_']*(?:\.[\p{L}_][\p{L}\p{N}_']*)*)/u)
    .map(t=>Object.hasOwn(known,t)&&known[t]?'<a href="#" data-decl="'+escapeText(known[t])+'">'+escapeText(t)+'</a>':code(t)).join('');
}
async function copyText(button,text){
  const label=button.textContent;
  try {
    await navigator.clipboard.writeText(text);
    button.textContent='Copied';
    button.disabled=true;
    setTimeout(()=>{button.textContent=label;button.disabled=false},1500);
  } catch {
    const source=document.createElement('textarea');
    source.readOnly=true;
    source.value=text;
    source.setAttribute('aria-label',label+' manually');
    button.replaceWith(source);
    source.select();
  }
}
function englishPanel(item){
  if(item.stale)return '<p class="note">The Lean source changed. Review the English reading and update its hash.</p>';
  if(!item.tex)return '';
  const generated=item.custom===false;
  const title=generated?'Automatic rendering':'In plain English';
  return '<details class="english"><summary>'+title+'</summary>'+
    (generated?'<p class="note">Generated from Lean. Check the source for omitted arguments, casts and notation.</p>':'')+
    typeset(item.tex,item.targets)+'<button id="copy-tex">Copy LaTeX</button></details>';
}
function libraryView(l,badge,ax,lean,key) {
  const id=activeKey(), item=model.catalog[id], root=!trail.length;
  const headline=root?l.title:item.name;
  const source=escapeText(item.file+' · '+item.line);
  const deps=item.refs.filter(n=>['abbrev','structure','def'].includes(model.catalog[n].kind));
  const steps=item.refs.filter(n=>!deps.includes(n));
  const construction=root && steps.includes(l.construction) ? l.construction : null;
  const count=Object.keys(model.catalog).length;
  const target=id===l.name&&root;
  const split=item.code.match(/^([\s\S]*?) :=(?= by\b|\n)/);
  const hasProof=['theorem','lemma'].includes(item.kind)&&split;
  const statement=hasProof?split[1]:item.code;
  const proof=hasProof?item.code.slice(split[0].length).trim():'';
  const history=trail.length?'<div class="crumbs"><button id="back">← Back</button><button id="root">'+escapeText(l.caption)+'</button><span>'+escapeText(item.kind)+'</span></div>':
    '<div class="eyebrow">'+escapeText(l.caption)+' / page '+l.page+'</div>';
  const pane='<div class="code declaration"><button id="copy" aria-label="Copy Lean statement">Copy</button>'+
    '<pre>'+linkedCode(statement,item)+'</pre></div>'+
    englishPanel(item);
  const group=(title,items)=>items.length?'<h3>'+title+'</h3><div class="chips">'+items.map(chip).join('')+'</div>':'';
  const proofTicket=target?ticketHTML(key,verifyLabel(l))+
    (ax&&lean==='passed'?'<details><summary>Lean axioms · '+ax.length+'</summary><pre>'+escapeText(ax.join('\n')||'None')+'</pre></details>':''):'';
  const article=$('info');
  article.innerHTML=history+'<h1>'+escapeText(headline)+'</h1>'+
    (target?'<div class="status"><span>'+escapeText(item.name)+'</span><span class="badge">'+escapeText(badge)+'</span></div>':'')+
    (construction?'<div class="construction">Construction '+chip(construction)+'</div>':'')+
    pane+(target&&l.note?'<p class="note">'+escapeText(l.note)+'</p>':'')+'<div class="origin">'+source+'</div>'+
    group('Definitions',deps)+
    (proof?'<details class="term"><summary>Lean proof</summary><pre>'+linkedCode(proof,item)+'</pre></details>':'')+
    group('Supporting results',steps.filter(n=>n!==construction))+proofTicket+
    (target && l.checks.length?'<h3>Computational inputs</h3>'+l.checks.map(k=>ticketHTML(k)).join(''):'');
  if(!root){
    $('back').onclick=backOne;
    $('root').onclick=()=>choose(selected,false);
  }
  $('copy').onclick=()=>copyText($('copy'),statement);
  const copy=$('copy-tex');
  if(copy)copy.onclick=()=>copyText(copy,item.tex);
  for(const el of article.querySelectorAll('.reading [data-decl]')){
    el.setAttribute('role','button');el.tabIndex=0;el.title='Open '+el.dataset.decl;
    el.onkeydown=e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();el.click()}};
  }
  $('find').hidden=false;
  $('find').title='Search '+count+' Lean declarations (⌘ K)';
}
function openDecl(key){
  if(!Object.hasOwn(model.catalog,key))return;
  const article=$('info');
  trail.push({key,scroll:article.scrollTop,open:[...article.querySelectorAll('details')].map(d=>d.open)});
  draw();article.scrollTop=0;
}
function backOne(){
  if(!trail.length)return;
  const prev=trail.pop();
  draw();
  $('info').querySelectorAll('details').forEach((d,i)=>d.open=prev.open[i]);
  $('info').scrollTop=prev.scroll;
}
function searchLibrary(){
  const dialog=$('search'),input=dialog.querySelector('input');
  dialog.showModal();input.value='';input.focus();
  const list=Object.entries(model.catalog).sort((a,b)=>a[1].name.localeCompare(b[1].name));
  function results(){
    const q=input.value.toLowerCase().trim();
    const found=list.filter(([k,x])=>[x.name,x.kind,x.file].join(' ').toLowerCase().includes(q));
    function rank([k,x]){
      const name=x.name.toLowerCase();
      return name===q?0:name.startsWith(q)?1:name.includes(q)?2:3;
    }
    found.sort((a,b)=>rank(a)-rank(b));
    $('hits').innerHTML='<div class="hit-total">'+found.length+' declarations</div>'+
      found.map(([k,x])=>'<button data-decl="'+escapeText(k)+'"><b>'+escapeText(x.name)+'</b><small>'+escapeText(x.kind+' · '+x.file.split('/').pop()+':'+x.line)+'</small></button>').join('');
    $('hits').scrollTop=0;
  }
  input.oninput=results;
  input.onkeydown=e=>{if(e.key==='Enter'){e.preventDefault();e.stopPropagation();$('hits').querySelector('button')?.click()}};
  results();
}
document.addEventListener('click',e=>{
  const el=e.target.closest('[data-decl]');
  if(el){
    e.preventDefault();
    if($('search').open)$('search').close();
    openDecl(el.dataset.decl);
  }else if(e.target.id==='find')searchLibrary();
});
document.addEventListener('keydown',e=>{
  if(!model?.catalog||!Object.keys(model.catalog).length||document.querySelector('dialog[open]'))return;
  if((e.metaKey||e.ctrlKey)&&e.key.toLowerCase()==='k'){e.preventDefault();searchLibrary()}
  if(e.key==='Escape')backOne();
});

// Each result lives on its own batch. Only the active batch renders.
let translator = null, translationReady = false, translatorError = false, serial = 0;
let watchdog, pending = null, loadedPercent = 0;
function watchTranslation(ms) {
  clearTimeout(watchdog);
  watchdog=setTimeout(translationFailure,ms);
}
function translationFailure() {
  clearTimeout(watchdog);
  translator?.terminate();
  translator=null;
  pending=null;
  translationReady=false;
  translatorError=true;
  paintTranslations();
}
function loadTranslation() {
  if (translator || translatorError || !$('translate').checked) return;
  loadedPercent=0;
  try {
    const t = new Worker('./mt/translator.js');
    translator=t;
    watchTranslation(90000);
    t.onerror=()=>{ if (t===translator) translationFailure() };
    t.onmessage=({data})=>{
      if(t!==translator)return;
      if(data.error) return translationFailure();
      if(data.ready) {
        clearTimeout(watchdog);
        translationReady=true;
      } else if(data.progress!=null){
        loadedPercent=data.progress;
        watchTranslation(90000);
      } else if(pending && pending.id===data.id && pending.index===data.index){
        clearTimeout(watchdog);
        pending.batch.english[data.index]=data.english;
        pending=null;
      }
      paintTranslations();
    };
  } catch { translationFailure(); }
}
function paintTranslations() {
  const b=batches[active],enabled=$('translate').checked;
  $('results').classList.toggle('bilingual',enabled);
  $('translate-info').hidden=!enabled;
  if(!b||!enabled)return;
  if(!b.english)b.english=[];
  let next=-1;
  Array.from($('cards').children).forEach((el,i)=>{
    const target=el.querySelector('.english-output');
    const text=b.english[i];
    const complete=b.samples[i].length>0 && (!busy || Array.from(b.samples[i]).length===b.length);
    if(complete && text==null && next<0)next=i;
    const hint=translatorError?'Unavailable':!complete?(busy?'Waiting for text…':'—'):
      translationReady?'Translating…':'Loading translator…';
    target.textContent=text==null?hint:text.continuation;
    target.classList.toggle('muted',text==null);
    const opening=el.querySelector('.english-opening');
    if(opening)opening.textContent=text==null?'…':text.opening;
    el.querySelector('.copy-en').disabled=!text?.continuation;
  });
  const missed=translatorError&&next>=0;
  $('retry').hidden=!missed;
  $('translation-status').textContent=missed?'Couldn’t load the English translation.':
    !translationReady&&!translatorError?(loadedPercent===100?'Starting translator…':
      'Loading translator · '+loadedPercent+'% of 39 MB'):
    'English is machine-translated in your browser with Mozilla Firefox Translations. Translations may be inaccurate.';
  if(!translatorError && !translator)loadTranslation();
  if(translationReady && !pending && next>=0){
    pending={batch:b,index:next,id:++serial};
    watchTranslation(30000);
    translator.postMessage({id:serial,index:next,opening:b.prompt,continuation:b.samples[next]});
  }
}
function labeledText(opening,continuation,english) {
  const parts=[];
  if(english)parts.push('Machine translation · Mozilla Firefox Translations');
  if(opening.trim()) {
    const quoted=opening.split(/\r\n|[\r\n\u2028\u2029]/).map(line=>'> '+line).join('\n');
    parts.push('Opening line\n'+quoted);
  }
  if(continuation)parts.push((english?'Translated continuation':'Generated text')+'\n'+continuation);
  return parts.join('\n\n');
}
function bilingualCard(card,batch,i) {
  const pair=document.createElement('div');
  pair.className='pair';
  if(batch.prompt.trim()){
    pair.innerHTML='<div class="original prompt-block"><div class="column-label">Opening line</div><p class="poem opening" lang="zh-Hant" dir="auto"></p></div>'+
      '<div class="translated prompt-block"><div class="column-label">Opening line · English</div><p class="english opening english-opening" lang="en" dir="auto"></p></div>';
    pair.querySelector('.opening').textContent=batch.prompt;
  }
  pair.insertAdjacentHTML('beforeend',
    '<div class="original"><div class="column-label">Generated text</div><p class="poem generated" lang="zh-Hant"></p></div>'+
    '<div class="translated"><div class="column-label">Translated English</div><p class="english english-output muted" lang="en"></p></div>');
  card.append(pair);
  const duplicate=card.querySelector('.copy').cloneNode(true);
  duplicate.className='copy-en';
  duplicate.lastChild.textContent='Copy English';
  duplicate.onclick=()=>{
    const {opening,continuation}=batch.english[i];
    copy(labeledText(opening,continuation,true));
  };
  duplicate.disabled=true;
  card.querySelector('.copy').lastChild.textContent='Copy Chinese';
  card.querySelector('.tools').append(duplicate);
}
$('translate').onchange=paintTranslations;
$('retry').onclick=()=>{translatorError=false;loadedPercent=0;paintTranslations()};

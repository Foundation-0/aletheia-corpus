  1: 
// [LINE 2 TRUNCATED: 1433 chars] const meta = {"page":"~＊。我你愛\n來，的也年一了唱月還 ？花兒聽是夢嗎得在知妳春聲呀如不時歌見歲記忘有問誰名說裏字生君明今青又給日候白人都風千去早初相想昨麼天她道衣輕開晚這要 ... 128,128]],["pointer.q",[128,128]],["pointer.k",[128,128]]]};
// [LINE 3 TRUNCATED: 3407890 chars] const packed = 'Jo+wP5m5Dr0mj7A/mbkOvZm5Dr2ZuQ69Jo+wP5m5Dr0zivs/mbkOvZm5Dr2ZuQ69mbkOvZm5Dr2ZuQ69mbkO ... mfSj0W07s9GxYPvSzqAz0jPpw9FrYQvczBjjvca768dDF+PJsU77zcg1+8';
  4: const $ = id => document.getElementById(id);
  5: const vocab = new Set(meta.page);
  6: const batches = [];
  7: let active = -1, busy = false, worker, toastTimer;
  8: 
  9: function notify(text) {
 10:   $('toast').textContent = text;
 11:   clearTimeout(toastTimer);
 12:   toastTimer = setTimeout(() => $('toast').textContent='', 2400);
 13: }
 14: function refresh() {
 15:   $('tv').textContent = Number($('temp').value).toFixed(2);
 16:   $('lv').textContent = $('length').value;
 17:   const text = $('prompt').value;
 18:   const chars = Array.from(text);
 19:   const unknown = [...new Set(chars.filter(c=>!vocab.has(c)))];
 20:   $('size').textContent = chars.length+' / 256';
 21:   $('hint').classList.toggle('warn',!!unknown.length);
 22:   $('hint').textContent = unknown.length ?
 23:     'Encoded as ＊: '+unknown.slice(0,8).join(' ')+(unknown.length>8?' …':'') :
 24:     text ? 'Try a few Traditional Chinese characters.' : 'An empty prompt starts with ~.';
 25: }
 26: $('controls').oninput = refresh;
 27: $('reset').onclick = ()=>{
 28:   for (const k of ['temp','length','seed']) $(k).value=$(k).defaultValue;
 29:   $('count').value='3';
 30:   refresh();
 31: };
 32: function prompt(text) {
 33:   $('prompt').value = text;
 34:   $('prompt').focus();
 35:   refresh();
 36: }
 37: document.querySelectorAll('.examples button').forEach(el => el.onclick=()=>prompt(el.textContent));
 38: $('vocab').onclick = ()=>$('list').showModal();
 39: $('close').onclick = ()=>$('list').close();
 40: for (const c of vocab) {
 41:   const b = document.createElement('button');
 42:   b.textContent = c==='\n'?'↵':c===' '?'␣':c;
 43:   b.onclick = ()=>{
 44:     const p = $('prompt');
 45:     if (p.value.length-p.selectionEnd+p.selectionStart>=256) return notify('Prompt is full');
 46:     p.setRangeText(c,p.selectionStart,p.selectionEnd,'end');
 47:     refresh();
 48:     $('list').close();
 49:     p.focus();
 50:   };
 51:   $('chars').append(b);
 52: }
 53: function controls() {
 54:   $('page').textContent = (active+1)+' / '+batches.length;
 55:   $('prev').disabled = busy || active<=0;
 56:   $('next').disabled = busy || active>=batches.length-1;
 57:   $('reuse').hidden = busy || active<0;
 58:   $('action').textContent = busy?'Stop':'Generate';
 59: }
 60: function restore(b) {
 61:   $('prompt').value=b.prompt;
 62:   $('prefix').checked=b.prefix;
 63:   $('count').value=b.count;
 64:   $('seed').value=b.seed;
 65:   $('length').value=b.length;
 66:   $('temp').value=b.temperature;
 67:   refresh();
 68: }
 69: $('reuse').onclick=()=>{restore(batches[active]);notify('Prompt and settings restored')};
 70: $('prev').onclick=()=>{active--;render()};
 71: $('next').onclick=()=>{active++;render()};
 72: 
 73: async function copy(text) {
 74:   try { await navigator.clipboard.writeText(text); }
 75:   catch {
 76:     const aux=document.createElement('textarea');
 77:     aux.value=text;
 78:     document.body.append(aux);
 79:     aux.select();
 80:     const copied=document.execCommand('copy');
 81:     aux.remove();
 82:     if(!copied)return notify('Select the text to copy it manually');
 83:   }
 84:   notify('Copied poem');
 85: }
 86: function render() {
 87:   controls();
 88:   const batch=batches[active];
 89:   $('params').textContent='Temp '+batch.temperature.toFixed(2)+'  /  '+batch.length+' new characters'+(batch.stopped?'  /  Stopped':'');
 90:   $('cards').replaceChildren();
 91:   batch.samples.forEach((value,i)=>{
 92:     const card=document.createElement('article');
 93:     card.innerHTML='<div class="row"><span class="tag"><b></b><span></span></span><div class="tools"><button class="continue">Continue</button><button class="copy"><svg><use href="#copy"/></svg>Copy</button></div></div>';
 94:     card.querySelector('b').textContent=String(i+1).padStart(2,'0');
 95:     card.querySelector('.tag span').textContent='Seed '+((batch.seed+i)>>>0);
 96:     bilingualCard(card,batch,i);
 97:     card.querySelector('.generated').textContent=value;
 98:     const full=()=>batch.prompt+batch.samples[i];
 99:     card.querySelector('.copy').onclick=()=>copy(labeledText(batch.prompt,batch.samples[i],false));
100:     card.querySelector('.continue').onclick=()=>{
101:       const raw=full();
102:       const text=Array.from(raw).slice(-256).join('');
103:       $('prefix').checked=batch.prefix && text===raw;
104:       prompt(text);
105:       $('prompt').setSelectionRange(text.length,text.length);
106:       $('prompt').scrollTop=$('prompt').scrollHeight;
107:       if(text!==raw)notify('Using the last 256 characters');
108:       else notify('Added to the opening line');
109:     };
110:     $('cards').append(card);
111:   });
112:   paintTranslations();
113: }
114: function fail(message) {
115:   if(busy) batches[active].stopped=true;
116:   busy=false;
117:   $('status').textContent='Sampling unavailable';
118:   $('error').textContent=message;
119:   $('run').disabled=true;
120:   if(active>=0)render();
121: }
122: function generate() {
123:   if(busy) {
124:     batches[active].stopped=true;
125:     busy=false;
126:     worker.terminate();
127:     render();
128:     init(false);
129:     return;
130:   }
131:   if(!$('controls').reportValidity())return;
132:   const text=$('prompt').value;
133:   const prefix=$('prefix').checked;
134:   const input=(prefix && !text.startsWith('~')?'~':'')+text || '~';
135:   const count=Number($('count').value);
136:   const seed=$('seed').value===''?crypto.getRandomValues(new Uint32Array(1))[0]:Number($('seed').value);
137:   const config={prompt:text, prefix, input, length:Number($('length').value), temperature:Number($('temp').value), count, seed};
138:   batches.push({...config,samples:Array(count).fill('')});
139:   if(batches.length>50)batches.shift();
140:   active=batches.length-1;
141:   busy=true;
142:   render();
143:   $('status').textContent='Sampling locally';
144:   worker.postMessage(config);
145:   if(matchMedia('(max-width:720px)').matches && batches.length>1)$('results').scrollIntoView({behavior:'smooth'});
146: }
147: $('controls').onsubmit=e=>{e.preventDefault();generate()};
148: $('prompt').onkeydown=e=>{
149:   if(e.key==='Enter'&&(e.metaKey||e.ctrlKey)&&!$('run').disabled&&!busy){e.preventDefault();generate()}
150: };
151: function init(first) {
152:   $('run').disabled=true;
153:   const url=URL.createObjectURL(new Blob([$('worker').textContent],{type:'text/javascript'}));
154:   worker=new Worker(url);
155:   worker.onerror=e=>fail(e.message || 'Could not start the local worker. Try reopening in Chrome.');
156:   worker.onmessage=({data:d})=>{
157:     if(d.error)return fail(d.error);
158:     if(d.ready){
159:       URL.revokeObjectURL(url);
160:       $('run').disabled=false;
161:       $('status').textContent='Ready locally';
162:       if(first)generate();
163:     } else if(d.done){
164:       busy=false;
165:       controls();
166:       paintTranslations();
167:       $('status').textContent='Ready locally';
168:     } else {
169:       batches[active].samples[d.i]=d.text;
170:       $('cards').children[d.i].querySelector('.generated').textContent=d.text;
171:       if(Array.from(d.text).length===batches[active].length)paintTranslations();
172:     }
173:   };
174:   const bytes=Uint8Array.from(atob(packed),c=>c.charCodeAt(0)).buffer;
175:   worker.postMessage({meta,bytes},[bytes]);
176: }
177: refresh();

// Run from results/: node plot.cjs <scores.tsv >accuracy.svg
// With references: cat scores.tsv ../../../figures/cifar100-vs-nn.svg | node plot.cjs --published >published.svg
(async () => {
  let input = '';
  for await (const chunk of process.stdin) input += chunk;
  const rows = Object.fromEntries(input.split('<', 1)[0].trim().split('\n').slice(1).map(line => {
    const [split, id, bytes, hits, total, accuracy] = line.split('\t');
    return [split+'/'+id, {bytes:+bytes, p:hits/total, accuracy}];
  }));
  const selected = [
    ['py17','Python'], ['wasm42','Wasm'], ['py167','Python'], ['cooccur','Python'],
    ['pairs256','Native'], ['pairs1024','Native'], ['rules','Native'], ['photos','Native']
  ];
  const ink='#142F3A', gray='#45616D', green='#006D55', rust='#A23D22';
  const bg='#FCFBF7', grid='#D4DDDA';
  const test=id=>rows['test/'+id];
  const color=id=>id==='rules'?green:id==='photos'?rust:ink;
  const fmt=n=>n.toLocaleString('en-US');
  const mb=id=>(test(id).bytes/1e6).toFixed(2)+' MB';
  const title=test('rules').accuracy+' on CIFAR-100 in '+mb('rules');

  const svg=['<svg xmlns="http://www.w3.org/2000/svg" width="1800" height="1080" viewBox="0 0 1800 1080" role="img" aria-labelledby="title description">',
    '<title id="title">'+title+'</title>',
    '<desc id="description">CPU classifiers trained and run without imports or kernel ridge regression. The chart plots official test accuracy against deployed file size on a log scale. The table gives both validation and test results. Only the last classifier uses training images at inference.</desc>',
    '<rect width="1800" height="1080" fill="'+bg+'"/>',
    '<style>text {font-family: system-ui, -apple-system, BlinkMacSystemFont, Segoe UI, sans-serif; font-variant-numeric: tabular-nums} .label {stroke:'+bg+';stroke-linejoin:round;stroke-width:7px;paint-order:stroke}</style>'];
  function text(x,y,label,size=26,col=ink,weight=400,anchor='start',attrs='') {
    svg.push('<text x="'+x+'" y="'+y+'" font-size="'+size+'" font-weight="'+weight+'" fill="'+col+'" text-anchor="'+anchor+'" '+attrs+'>'+label+'</text>');
  }
  function line(x,y,endX,endY,col=grid,width=1) {
    svg.push('<path d="M'+x+' '+y+' L'+endX+' '+endY+'" fill="none" stroke="'+col+'" stroke-width="'+width+'"/>');
  }

  if (process.argv[2] === '--published') {
    // Reuse the five paper results, FP32 estimates and links in the earlier figure.
    const desc = input.match(/<desc[^>]*>([^<]+)<\/desc>/)?.[1] ?? '';
    const pattern = / (ResNet-\d+|Wide ResNet-[\d-]+|PyramidNet \+ ShakeDrop) \(([^()]+)\) scored ([\d.]+%) with about [\d.]+M parameters \(([\d.]+ MB) as FP32 weights\)\. (https:\/\/arxiv\.org\/\S+)/g;
    const papers = Array.from(desc.matchAll(pattern), ([,name,recipe,accuracy,fp32,url]) => ({
      name, accuracy, fp32, url, p:parseFloat(accuracy)/100,
      recipe:recipe.split(' · ')[0]
    }));
    if (papers.length !== 5) throw Error('Expected the five references from cifar100-vs-nn.svg');

    const find = name=>papers.find(p=>p.name===name).accuracy;
    const subtitle='The no-import classifier scores between ResNet-20 ('+find('ResNet-20')+') and ResNet-164 ('+find('ResNet-164')+') on the official test set.';
    svg[2]='<desc id="description">'+subtitle+' Rows are sorted by test accuracy. Heuristic sizes count all files needed for inference. Network sizes estimate the FP32 weights alone. Each network row links to its paper.</desc>';
    const names={py17:'17 rules', wasm42:'42 patch rules', py167:'167 patch rules',
      cooccur:'Co-occurring patterns', pairs256:'256 rule pairs', pairs1024:'1,024 rule pairs',
      rules:'Learned rules', photos:'Stored training photos'};
    const classifiers=selected.map(([id,recipe])=>({
      id,name:names[id],recipe,...test(id),val:rows['val/'+id].accuracy
    }));

    text(72,56,'CIFAR-100   /   100 CLASSES   /   10,000 TEST IMAGES',24,gray,650);
    text(68,158,title,84,ink,650);
    text(72,218,subtitle,33);
    [[72,green,'Heuristics without imports or kernel ridge regression'],[940,rust,'Published neural networks']].forEach(([x,c,s])=>{
      line(x,272,x+40,272,c,13);
      text(x+54,281,s,28,c,600);
    });

    const head=[[72,'Classifier'],[395,'Runtime or recipe'],[730,'Test accuracy'],
      [1240,'Validation'],[1490,'Test model files'],[1728,'FP32 weights']];
    head.forEach(([x,s],i)=>text(x,344,s,24,gray,550,i<3?'start':'end'));
    line(72,362,1728,362,grid,2);
    [...classifiers,...papers].sort((a,b)=>b.p-a.p).forEach((r,i)=>{
      const y=391+i*44, c=r.url?rust:green, highlight=r.id==='rules';
      if (highlight) svg.push('<rect x="56" y="'+(y-21)+'" width="1688" height="43" rx="5" fill="#E3F0E9"/>');
      if (r.url) svg.push('<a href="'+r.url+'">');
      line(730,y,955,y,'#E6E9E5',13);
      line(730,y,730+225*r.p,y,c,13);
      text(72,y+8,r.name,25,c,highlight?700:550);
      text(395,y+8,r.recipe,24,gray);
      text(1080,y+8,r.accuracy,27,c,650,'end');
      text(1240,y+8,r.val ?? '—',25,r.val?ink:gray,400,'end');
      if (r.bytes) text(1490,y+8,fmt(r.bytes)+' B',25,ink,highlight?650:400,'end');
      if (r.fp32) text(1728,y+8,'≈ '+r.fp32,25,ink,400,'end');
      if (r.url) svg.push('</a>');
    });
    line(72,959,1728,959,grid,2);
    text(72,994,'Heuristic files include code, learned state and any reference photos. OS and runtime excluded. Neural net sizes estimate FP32 weights only.',22,ink);
    text(72,1027,'Validation uses a 5,000-image tuning split. Only the photo model changes size for validation ('+fmt(rows['val/photos'].bytes)+' B).',22,gray);
    text(72,1061,'A dash means no published score on this validation split. Sources are linked in the SVG.',20,gray);
    text(1728,1061,'github.com/Trinkle23897/beating-neural-nets',19,gray,550,'end');
    svg.push('</svg>');
    return console.log(svg.join('\n'));
  }

  text(70,77,'CIFAR-100    /    CPU ONLY    /    NO IMPORTS OR KERNEL RIDGE REGRESSION',27,gray,650,'start','xml:space="preserve" letter-spacing="1.4"');
  text(65,197,title,105,ink,700,'start','letter-spacing="-3"');
  text(72,265,'That includes the program and all its learned rules. It needs no training photos to classify a new image.',34,gray);
  line(72,319,1728,319,grid,2);

  const x0=145, x1=900, top=425, bottom=804;
  const x=b=>x0+(x1-x0)*(Math.log10(b)-2.7)/5.4;
  const y=p=>bottom-(bottom-top)*p;
  text(74,379,'Official test accuracy',30,ink,650);
  for (let k=0;k<=4;k++) {
    const h=y(k/4);
    line(x0,h,x1,h,grid);
    text(x0-16,h+8,(25*k)+'%',23,gray,400,'end');
  }
  const ticks=['1 KB','10 KB','100 KB','1 MB','10 MB','100 MB'];
  ticks.forEach((label,i)=>{
    const p=x(10**(3+i));
    line(p,bottom,p,bottom+7,gray);
    text(p,bottom+37,label,23,gray,400,'middle');
  });
  text((x0+x1)/2,892,'Deployed file size (log scale)',26,gray,550,'middle');

  // Label only a few points. The adjacent table gives all exact values.
  function label(id,label1,label2,dx,dy,anchor) {
    const col=color(id), {bytes,p}=test(id), u=x(bytes)+dx, v=y(p)+dy;
    text(u,v,label1,29,col,650,anchor,'class="label"');
    if(label2)text(u,v+31,label2,24,col,400,anchor,'class="label"');
  }
  label('wasm42',test('wasm42').accuracy,fmt(test('wasm42').bytes)+' B Wasm',20,20,'start');
  const mid=test('pairs256'), mx=x(mid.bytes), my=y(mid.p);
  line(mx-15,my-14,mx-5,my-5,gray,1.5);
  label('pairs256',test('pairs256').accuracy+' at 21 KB','',-16,-18,'end');
  label('rules',test('rules').accuracy,mb('rules'),-17,-48,'end');
  label('photos',test('photos').accuracy,'Includes 50k training photos',15,55,'end');
  for(const [id] of selected){
    const {bytes,p}=test(id), u=x(bytes), v=y(p);
    const mark=id==='photos'?
      '<path d="M'+u+' '+(v-16)+' l16 16 l-16 16 l-16 -16 Z"':
      '<circle cx="'+u+'" cy="'+v+'" r="'+(id==='rules'?14:10)+'"';
    svg.push(mark+' fill="'+color(id)+'" stroke="'+bg+'" stroke-width="3"/>');
  }

  // The table and plot use the same test deployments.
  const cols=[1197,1242,1546,1712];
  ['Deployed bytes','Runtime','Validation','Test'].forEach((h,i)=>
    text(cols[i],379,h,25,gray,650,i===1?'start':'end'));
  line(992,401,1728,401,grid,2);
  selected.forEach(([id,host],i)=>{
    const base=446+58*i, r=test(id), strong=id==='rules'||id==='photos';
    if (strong) svg.push('<rect x="980" y="'+(base-38)+'" width="755" height="55" rx="8" fill="'+(id==='rules'?'#DFEFE8':'#F9E8DF')+'"/>');
    [fmt(r.bytes),host,rows['val/'+id].accuracy,r.accuracy].forEach((s,c)=>{
      text(cols[c],base,s,c===1?28:32,strong?color(id):ink,
           c===3||strong?650:400,c===1?'start':'end');
    });
  });
  line(72,933,1728,933,grid,2);
  text(72,971,'Only the last row uses training photos at inference. Its 45k-photo validation build is '+(rows['val/photos'].bytes/1e6).toFixed(2)+' MB. Its test run used 41.2 GiB peak RAM.',25,ink,500);
  text(72,1002,'Sizes exclude the OS and runtime. KB = 1,000 bytes. The Wasm port reproduces every prediction of the 1,704 B Python version.',23,gray);
  text(72,1032,'Validation (5k) was used for tuning. This round’s test predictions were frozen before scoring. Earlier KRR work used the same test set (10k).',23,gray);
  text(72,1061,'Code and per-image predictions at github.com/Trinkle23897/beating-neural-nets/tree/main/cifar100/no-imports',22,gray);
  svg.push('</svg>');
  console.log(svg.join('\n'));
})();

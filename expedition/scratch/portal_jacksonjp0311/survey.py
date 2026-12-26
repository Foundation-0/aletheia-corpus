import os,sys,json,re,heapq,resource,collections
from pathlib import Path
c=Path(os.environ['C']);result=Path('survey');result.mkdir(exist_ok=True)
filep=re.compile(r'\.(?:py|mjs|jsx?|vue|tsx?|rs|pyi|go|cpp|c|cu|cc|h|hpp|sh|ps1|scala|lean|lua|jl|zig|java|swift|cs|rb|kt|r|svelte|html?|wgsl|sql|m)$',re.I)
docs=re.compile(r'\.(?:tex|md|txt)$',re.I)
scorep=re.compile(r'\b(?:sqrt|log|exp|cos|sin|norm|softmax|relu|atan2|argmax|sum|mean|std|einsum|dot|matmul|qr|outer|linalg|normalize|svd|sigmoid|clamp|clip|softplus|pow|round|abs|max|min|median|var|sort|sorted|rank|split|hashlib|sha256|reduce|map|filter|validate|append|push|parse|verify)\b',re.I)
defs=re.compile(r'^\s*(?:(?:pub|export|async|unsafe|static|pub\(crate\)|const) +)*(?:class|fn|def|function|struct|func|theorem|lemma|impl|enum|type|interface)\s+([\w.]+)')
op=re.compile(r'\s[-+*/@&|%<>^]\s|\*\*|[-+*]=| >=| <=| == | != |\\(?:frac|sum|begin\{equation|leq|geq|infty|prod|theta|Delta)|=>')
check=re.compile(r'\b(?:assert\w*|expect|require|should|CHECK|pytest\.raises|self\.assert\w*)\b',re.I)
testp=re.compile(r'(?:^|[/_.-])(?:test[s_\.-]|spec[./]|bench|demo|smoke|experiment|eval|ablation|validate|verif|regression|examples?)',re.I)
params=re.compile(r'(?i)\b\w*(?:threshold|alpha|beta|depth|temperature|weight|seed|limit|epsilon|gamma|batch_size|margin|decay|lambda|ratio|cutoff|learning_rate|radius|epoch|width|_dim|steps|penalty|tolerance|scale|tol|rank|_lr|top_k|capacity|tau|sigma|eta|momentum)\w*\s*(?::\s*\w+\s*)?[:=]\s*[-\d.]+')
core=re.compile('(?i)engine|score|simulat|model|dynamics|core|kernel|operator|attention|learn|train|transform|spectr|geom|quant|rank|solver|memory|algorithm|math|proof|compute|equation|predict|infer|loss|update|optim|measure|audit|policy|route|metric|indexer|search|validator|parser|verify|extract|gating|resonance|coheren|converg|consensus|evaluate')
exclude=re.compile(r'(?i)(?:node_modules|/vendor/|\.min\.|bundle\.js|/dist/|/build/|/third_party/|\.map$|/venv/|/\.venv/|/target/|package-lock)')
def top(a,n,v):
 if len(a)<n:heapq.heappush(a,v)
 elif v>a[0]:heapq.heapreplace(a,v)
for obj in map(json.loads,open('repos.jsonl')):
 name=obj['name'];d=c/name;dest=result/(name+'.json')
 if dest.exists() or not (d/'.tree').exists() or name not in [s.split()[0] for s in open('sources.log')]:continue
 counts=collections.Counter();picks=collections.defaultdict(list); refs=collections.Counter()
 with (d/'.tree').open() as tree:
  for item in tree:
   fn=item.rstrip().split('\t')[-1];f=d/fn
   counts['tree']+=1
   if not f.is_file() or exclude.search('/'+fn):continue
   if f.suffix in ('.json','.jsonl','.csv'):
    counts['data']+=1
    if testp.search(fn) or core.search(fn):top(picks['data'],6,(int(bool(testp.search(fn))),fn,1,'',''))
    continue
   if re.search(r'(?i)(^|/)readme[^/]*$',fn):continue
   mode='doc' if docs.search(fn) else 'test' if testp.search(fn) else 'body'
   if mode!='doc' and not filep.search(fn):continue
   counts[mode]+=1; chosen={};key=''; has=0;defs_seen=0;boost=2*bool(core.search(f.stem))+bool(core.search(fn))
   with f.open(errors='replace') as stream:
    for i,line in enumerate(stream,1):
     s=line.strip(); counts['lines']+=1
     if not 5<=len(s)<=600:continue
     if 'github.com/' in s:
      refs.update(re.findall(r'github\.com/([\w.-]+/[\w.-]+)',s))
     if mode!='doc' and s.startswith(('#','//','/*','* ','import ','from ','<!--','"""')):continue
     m=defs.match(s)
     if m:key=m[1]; defs_seen+=1;counts['definitions']+=1
     if len(s)>260 and mode!='doc':continue
     o=op.findall(s);l=scorep.findall(s);ch=check.search(s);pm=params.search(s)
     if not (m or o or l or ch or pm or (mode=='doc' and ('$' in s or ' = ' in s)) or s.startswith(('return ','if ','match ','while '))):continue
     if any(k in s.lower() for k in ('password','secret','api_key','private key','access_token','authorization:','bearer ','ghp_','sk-')):continue
     a=boost+2*bool(core.search(key))+min(len(l),4)*2+min(len(o),5)+int('return ' in s)+int('=' in s)+int(bool(re.search(r'\d',s)))+int(bool(re.search(r'\d\.\d',s)))+int(bool(re.search(r' [@*/] |\*\*|\\frac',s)))*2-2*int(len(s)>145)
     if mode=='test':a+=6*bool(ch)
     if mode=='doc':a+=3*int(fn.endswith('.tex'))+2*int('$' in s or '\\' in s)
     has+=1
     for t in [mode]+(['param'] if pm else [])+(['check'] if ch else []):
      top(chosen.setdefault(t,[]),3,(a,-i,key,s[:175]))
   for t,values in chosen.items():
    a,i,key,s=max(values);top(picks[t],12,(a+min(has//20,3)+min(defs_seen//4,2),fn,-i,key,s))
   if chosen:counts['scored']+=1
 rec={'counts':dict(counts),'picks':{k:[row[:4] for row in sorted(v,reverse=True)] for k,v in picks.items()},'refs':refs.most_common(12)}
 dest.write_text(json.dumps(rec,indent=1)+'\n')
 print(name,counts['body'],counts['lines'],resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)

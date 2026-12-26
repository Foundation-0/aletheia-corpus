"""Run in the output dir, with full merge tree as argument. Source scan, not a Lean elaborator."""
from pathlib import Path
import json,re,sys,hashlib,subprocess,collections,gzip
root=Path(sys.argv[1]).resolve()
def git(*args): return subprocess.check_output(['git','-C',root,*args]).decode().strip()
diff=git('diff','--name-status','HEAD^1','HEAD')
if Path("../pr10_name_status.txt").exists() and diff != Path('../pr10_name_status.txt').read_text().strip(): raise ValueError('wrong diff')
data=dict(head=git('rev-parse','HEAD'),tree=git('rev-parse','HEAD^{tree}'),base=git('rev-parse','HEAD^1'),pr=git('rev-parse','HEAD^2'))
if data['tree']!=git('rev-parse','HEAD^2^{tree}') or git('status','--porcelain'): raise ValueError('dirty')
changes=dict((p,s) for s,p in (l.split('\t') for l in diff.splitlines()))
lean=[p for p in changes if p.endswith('.lean')]
def mod(p): return p[5:-5].replace('/','.')
def path(m): return 'lean/'+m.replace('.','/')+'.lean'
imports=re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.\'«»-]+)',re.M)
decl=re.compile(r'^(?:@\[.*?\]\s*)?(?:(?:private|public|protected|noncomputable|partial|meta|unsafe)\s+)*(theorem|lemma|abbrev|def|inductive|structure|class|instance|opaque|axiom|constant)\s+([^\s(:{\[]+)',re.M)
sus=re.compile(r'\b(?:sorry|sorryAx|admit|axiom|axioms|native_decide|implemented_by|unsafe|extern|skipKernelTC|ofReduceBool|ofReduceNat|trustCompiler|mkSorry|mkSyntheticSorry|addDecl|run_elab|setEnv|modifyEnv|Lean\.Environment\.add|Lean\.ofReduceBool)\b|^\s*(?:(?:private|public)\s+)?constants?\b',re.M)
seen={}; hits=[]; stats=collections.Counter();lines=collections.Counter(); groups=collections.Counter()
roots={}
for p in changes:
 if p.endswith('.json') and 'ComparatorChallenges' in p:
  j=json.loads((root/p).read_bytes()); roots[Path(p).stem]=j['solution_module']
data['manuscripts']={}
with open('manuscript_index.tsv','w') as idx:
 for p in changes:
  if not p.endswith(('.pdf','.md','.tex')):continue
  raw=(root/p).read_bytes()
  t=subprocess.check_output(['pdftotext',root/p,'-']).decode() if p.endswith('.pdf') else raw.decode()
  sections=collections.Counter()
  for i,line in enumerate(t.splitlines(),1):
   for mark in re.finditer(r'\\(mainchapter|chapter|section|subsection|readersec|label|begin\{(?:theorem|proposition|lemma|corollary|definition|proof|assumption)\})',line):
    sections[mark[1]]+=1
    print(p.split('/')[1][:6] if '/' in p else p,i,mark[1],line[mark.start():][:160],sep='\t',file=idx)
  data['manuscripts'][p]=dict(sha256=hashlib.sha256(raw).hexdigest(),words=len(t.split()),lines=t.count('\n'),pages=t.count('\f'),markers=sections)
with gzip.open('lean_index.tsv.gz','wt') as idx, gzip.open('imports.tsv.gz','wt') as im:
 def scan(p):
  if p in seen:return
  raw=(root/p).read_bytes(); s=raw.decode(); k=changes.get(p,'dep')
  if k!='dep' and Path("../checkout").is_dir() and (Path("../checkout")/p).read_bytes()!=raw: raise ValueError(p)
  stats[k+'_files']+=1;stats[k+'_lines']+=s.count('\n')
  if k=='A': groups['/'.join(p.split('/')[:4] if p.startswith(('lean/OAI/NumberTheory/','lean/OAI/AlgebraicGeometry/')) else p.split('/')[:3])]+=1
  links=imports.findall(s);seen[p]=links
  print(k,p,hashlib.sha256(raw).hexdigest(),','.join(links),sep='\t',file=im)
  for x in sus.finditer(s):
   i=s.count('\n',0,x.start())+1; hits.append((k,p,i,x[0].strip(),s.splitlines()[i-1].strip()[:160]))
  last=0;i=1
  for x in decl.finditer(s):
   i+=s.count('\n',last,x.start());last=x.start()
   print(p,i,x[1],x[2],sep='\t',file=idx);stats[k+'_'+x[1]]+=1
 for p in lean:scan(p)
 data['closures']={}
 for name,m in roots.items():
  q=[m]; done=set(); outside=set()
  while q:
   a=q.pop()
   if a in done:continue
   if not a.startswith(('OAI.', 'ComparatorChallenges.')):outside.add(a.split('.')[0]);continue
   done.add(a);p=path(a);scan(p);q.extend(seen[p])
  data['closures'][name]=dict(local=len(done),pr=sum(path(m) in changes for m in done),external=sorted(outside),challenges=[m for m in done if m.startswith('ComparatorChallenges')],prefixes=collections.Counter('.'.join(m.split('.')[:3]) for m in done).most_common(16))
data.update(counts=stats,groups=groups,hits=collections.Counter(x[3] for x in hits))
Path('scan.json').write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')
Path('matches.tsv').write_text(''.join('\t'.join(map(str,x))+'\n' for x in hits))

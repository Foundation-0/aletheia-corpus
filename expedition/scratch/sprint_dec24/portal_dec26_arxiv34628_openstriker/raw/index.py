import re,json,html,ast,hashlib,os,collections
from pathlib import Path as P
def j(f):return json.loads(P(f).read_text())
def dump(f,x):P(f).write_text(json.dumps(x,ensure_ascii=False,indent=1))
def digest(b):return hashlib.sha256(b).hexdigest()
def lines(p):return p.read_text().splitlines()
paths=[P('os',x['path']) for x in j('main.json')['tree'] if x['type']=='blob']+sorted(p for p in P('tex').rglob('*') if p.is_file())+[P('paper.txt'),P('site.txt')]+sorted(P('plots').glob('*.txt'))+sorted(P('ocr').glob('*.txt'))
rules={'numerical':r'\d','math':r'\$|\\(?:begin\{|end\{|\[|\]|\(|\)|frac|sum|nu|texttt)|[=≤≥∑<>]','constraints':r'limit|maximum|minimum|[ckmg]i?b\b|memory|GPU|CPU|hardware|power|disk|cost|speed|duration|time|latency|thread|storage|cap\b|swap|core\b|[0-9] ?(nm|hz)|ram\b|deadline|timeout|budget','failure':r'fail|disput|kill|violat|error|fals|invalid|not |limitat|problem|conjectur|open |challenge|future|risk|wrong|never|block|leak|avoid|bug|stop|withdraw|held|hold|conflict|exception|unresolved|omit|miss|warn|duplicat|stale|old|exclud|loss|ambigu|corrupt|obstruct|cannot|unknown|\?','procedures':r'algorithm|method|operation|process|procedure|claim|member|prover|threshold|loop|check|control|verify|audit|proof|hypothesis|theorem|lemma|proposition|build|execute|run\b|model|configuration|implementation|procedure|agent|recruit|wait|wake|retire|post|search|edit|delete'}
idx=[];inventory=[];defs=[];links=[];tables=[];texts=[]
for p in paths:
 b=p.read_bytes();f=str(p);row=dict(path=f,bytes=len(b),sha256=digest(b));inventory.append(row)
 if p.suffix in ['.png','.pdf']:continue
 s=b.decode();ll=s.splitlines(keepends=True);row['lines']=len(ll);texts.append('===== '+f+' =====\n'+s+'\n')
 if p.suffix=='.py':
  for node in ast.walk(ast.parse(s)):
   if isinstance(node,(ast.ClassDef,ast.FunctionDef,ast.AsyncFunctionDef)):
    defs.append([f,node.name,node.lineno,node.end_lineno,ast.get_source_segment(s,node)])
 if p.suffix=='.tex':
  for m in re.finditer(r'\\begin\{(tabular\*?|theorem|lemma|proposition|algorithm\*?|proof)\}.*?\\end\{\1\}|\\\[.*?\\\]',s,re.S):
   tables.append([f,1+s.count('\n',0,m.start()),m.group()])
 for n,l in enumerate(ll,1):
  tags=[k for k,v in rules.items() if re.search(v,l,re.I)]
  if p.suffix in ['.py','.lean','.sh','.service','.timer','.yml']:tags.append('source')
  if '|' in l and p.suffix=='.md' or '/tables/' in f:tags.append('table')
  for u in re.findall(r'https?://[^\s<>"\]}]+',l):links.append([f,n,u.rstrip(').,;')])
  idx.append([f,n,tags,l])
P('corpus.txt').write_text(''.join(texts))
with open('lines.jsonl','w') as g:
 for x in idx:g.write(json.dumps(x,ensure_ascii=False)+'\n')
dump('sources.json',inventory);dump('bodies.json',defs);dump('tex-blocks.json',tables)
s=P('paper.html').read_text()
math=[re.findall(r'\b(?:id|alttext)="([^"]*)"',m) for m in re.findall('<math .*?>',s)]
dump('math.json',math)
for f in ['paper.html','abs.html','site.html']:
 for u in re.findall(r'(?:src|href)="(https?://[^"]+)"',P(f).read_text()):links.append([f,None,html.unescape(u)])
dump('links.json',links)
dump('tex-tables.json',[[str(p),p.read_text()] for p in sorted(P('tex').rglob('*.tex')) if '\\begin{tabular' in p.read_text()])
r=j('walk.json');at={x['url']:x['id'] for x in r}
edges=[[x['id'],at.get(u),t,u,alt] for x in r if x['depth']<2 for t,u,alt in x.get('links',[])]
dump('edges.json',edges)
res=[]
for x in r:
 p=P('walk/%04d'%x['id']);q=p.with_suffix('.txt')
 if x.get('sha256') and x['status']=='200' and digest(p.read_bytes())!=x['sha256']:raise ValueError(x['url'])
 if x.get('mime')=='image/png' and not p.with_suffix('.png').exists():os.link(p,p.with_suffix('.png'))
 res.append([x['id'],x['depth'],x['status'],bool(x.get('challenge')),x['url'],x.get('final',''),x.get('bytes',0),x.get('sha256',''),q.read_text().splitlines()[0][:130] if q.exists() and q.stat().st_size else ''])
P('destinations.tsv').write_text('id\tdepth\tstatus\tchallenge\turl\tfinal\tbytes\tsha256\tfirst line\n'+''.join('\t'.join(map(str,t))+'\n' for t in res))
print(len(idx),len(defs),len(tables),len(links),len(math),len(inventory),len(edges),len(r))
print(collections.Counter(t for x in idx for t in x[2]))
print(len(set(x[2] for x in links)),len(j('tex-tables.json')))
print(collections.Counter(x[2] for x in edges),sum(1 for x in edges if x[1] is not None))
print('matching images')
for i in (6,*range(14,22)):
 b=P('walk/%04d'%i).read_bytes()
 print(i,[x['path'] for x in inventory if x['sha256']==digest(b)])

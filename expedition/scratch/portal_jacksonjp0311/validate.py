"""Check the recorded audit before deleting the temporary source trees."""
import ast, json, re, hashlib, os, resource
from collections import Counter
from pathlib import Path as P
from urllib.parse import unquote
C=P(os.environ['C'])
def check(b,msg):
 if not b:raise ValueError(msg)
def j(path):return json.loads(P(path).read_text())
g=j('LINK_DAG.json')
n=g['nodes']
check(Counter(v['depth'] for v in n.values())==dict(enumerate([1,13,75,642])) and all(v['ok'] and 'error' not in v for v in n.values()),'node coverage')
check(len(g['edges'])==894 and {v[2] for v in g['edges']}==set(n)-{g['root']},'reachability')
for a,i,b in g['edges']:check(n[a]['depth']+1==n[b]['depth'],b)
for a,i,b in g['cross_or_back']:check(n[a]['depth']>=n[b]['depth'],b)
print('DAG PASS',len(n),'reachable nodes',len(g['edges']),'forward edges',len(g['cross_or_back']),'other references',len(g['boundary']),'boundary entries')
r=[json.loads(row)['name'] for row in P('repos.jsonl').read_text().splitlines()]
check(len(r)==len(set(r))==195 and set(r)==set((C/'finalnames').read_text().splitlines()),'public inventory')
graph=P('AUTHOR_GRAPH_JACKSONJP0311.md').read_text()
prs=set()
counts=Counter()
shas=set(re.findall('[a-f0-9]{40}',graph))
for name in r:
 b,p,cm=(j('api/'+name+'.'+k+'.json') for k in ['branches','pulls','commits'])
 check(len({i['name'] for i in b})==len(b),name)
 counts.update(branches=len(b),other=sum(i['name']!='main' for i in b),pulls=len(p),recent=len(cm))
 for item in b+p+cm:check(item['sha'] in shas,(name,item))
 for item in p:
  ident=str(item['number'])
  prs.add('https://github.com/jacksonjp0311-gif/'+name+'/pull/'+ident)
  check(j('tips/'+name+'.pr'+ident+'.json'),name)
check(prs==set(j('api/open_pr_crosscheck.json')) and all(p in graph for p in prs),'PR cross-check')
check(counts==dict(branches=1325,other=1135,pulls=7,recent=787),'inventory totals')
print('CATALOG PASS',len(r),'repositories',dict(counts),'all listed SHAs and PR inventories')
links=re.findall(r'https://github.com/jacksonjp0311-gif/([^/]+)/blob/([0-9a-f]{40})/([^#]+)#L(\d+)',graph)
bad=[]
for repo,sha,fn,line in links:
 path=C/repo/unquote(fn)
 if not (path.is_file() and sha==(C/repo/'.snapshot').read_text().strip() and 1<=int(line)<=len(path.read_bytes().splitlines())):bad.append((repo,fn,line))
check(len(links)>300 and not bad,(len(links),len(bad),bad[:20]))
print('CATALOG PASS',len(links),'blob links matched source snapshots, paths and line ranges')
for f in P().glob('*.md'):
 doc=f.read_text()
 for fn in re.findall(r'\]\((?!https?://)([^)]+)\)',doc): check(P(unquote(fn.split('#')[0])).exists(),(f,fn))
 m=0
 for i,line in enumerate(doc.splitlines(),1):
  if not line.startswith('|'):m=0;continue
  size=line.count('|')
  check(m in (0,size),(f,i,m,size))
  m=size
print('LOCAL REPORT LINKS AND TABLES PASS')
hold=re.findall(r'^\| H(\d\d) ',P('UPSTREAM_CANDIDATES_HOLD.md').read_text(),re.M)
check(list(map(int,hold))==list(range(1,21)),'HOLD')
rag=j('INTERPOSE_RAG.json')
check(len(rag['rag_hits'])==8 and len(rag['pillar_matrix'])==7,'interposition')
print('HOLD and retrieval PASS',len(hold),'candidates',len(rag['rag_hits']),'direct hits',len(rag['pillar_matrix']),'pillar rows')
for f in P().glob('*.py'):
 check(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(f.read_text()))),f)
for mode in ['plain','optimized','warning']:
 check(P('probe_'+mode+'.log').read_text().startswith('rc 0 ') and hashlib.sha256(P('probe_'+mode+'.json').read_bytes()).hexdigest()=='261d9a6cf476292af3257c382b849a25d3e5aefa62bfaf7d453eb5ea8fdc3e8c',mode)
print('PASS zero bare assertions, three identical exact outputs and rc 0')
print('Validation ru_maxrss_KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

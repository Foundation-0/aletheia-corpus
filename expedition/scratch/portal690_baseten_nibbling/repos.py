import re,json,os,subprocess,concurrent.futures as cf
from urllib.parse import urlsplit
d=json.load(open('link_dag.json'))
R={}
for u,i in d['nodes'].items():
 v=urlsplit(u);a=v.path.strip('/').split('/')
 if v.hostname!='github.com' or len(a)<2 or a[0] in 'contact enterprise features open-source orgs resources security solutions topics'.split():continue
 k='/'.join(a[:2]).removesuffix('.git')
 if not re.fullmatch('[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+',k):continue
 R.setdefault(k.lower(),(i,k))
def run(item):
 i,k=item;f='repo_receipts/'+k.replace('/','__')+'.json'
 if os.path.exists(f) and 'error' not in json.load(open(f)):return
 r=dict(repo=k,depth=i)
 def api(s,many=False):
  p=subprocess.run(['gh','api','repos/'+k+s]+(['--paginate','--slurp'] if many else []),capture_output=True,timeout=150)
  if p.returncode:raise ValueError(p.stderr.decode()[:200])
  j=json.loads(p.stdout);return sum(j,[]) if many else j
 try:
  j=api('');r.update(isPrivate=j['private'],canonical=j['full_name'],default=j['default_branch'],license=(j['license'] or {}).get('spdx_id'))
  if j['private']:raise ValueError('private')
  b=api('/branches?per_page=100',True);r['branches']={x['name']:x['commit']['sha'] for x in b}
  r['openPRs']=[[x['number'],x['title'],x['head']['sha'],x['base']['ref']] for x in api('/pulls?state=open&per_page=100',True)]
  t=api('/git/trees/'+r['branches'].get(r['default'],r['default'])+'?recursive=1')
  r['treeTruncated']=t['truncated'];r['treeSHA']=t['sha']
  r['keyFiles']=[x['path'] for x in t['tree'] if x['type']=='blob' and re.search(r'(?i)(train|rollout|reward|grader|verifier|grpo|checkpoint|distill|quantiz|(^|/)(rl|env|environment|task|license|readme|loss|policy|advantage|agent)[._/s-])',x['path'])]
 except Exception as e:r['error']=str(e);print(k,str(e)[:100],flush=True)
 json.dump(r,open(f,'w'),indent=1)
print(len(R),flush=True)
with cf.ThreadPoolExecutor(5) as ex:list(ex.map(run,sorted(R.values())))

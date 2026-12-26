"""Read only public GitHub trees. Run with timeout -k 5 120 python3 -IB check_trees.py."""
from datetime import datetime, timezone
import hashlib
import json
import urllib.request

def get(url):
    with urllib.request.urlopen(url, timeout=20) as response:
        b = response.read()
        return json.loads(b), dict(url=url, date=response.headers.get('Date'),
                                   sha256=hashlib.sha256(b).hexdigest())

def tree(repo, branch='HEAD', recursive=True):
    url='https://api.github.com/repos/'+repo+'/git/trees/'+branch+('?recursive=1' if recursive else '')
    d, record=get(url)
    paths=[row['path'] for row in d['tree']]
    record.update(sha=d['sha'],truncated=d['truncated'],count=len(paths),
                  names_with_1210=[s for s in paths if '1210' in s],
                  top_level=[s for s in paths if '/' not in s][:60])
    if 'solved-conjectures' in repo:
        record.update(erdos_paths=[s for s in paths if s.startswith('results/erdos') and s.count('/')==1])
    result['trees'].append(record)
    return {r['path']:r['sha'] for r in d['tree']}

result={'access_utc':datetime.now(timezone.utc).isoformat(timespec='seconds'),'trees':[]}
repo='humanfia/math'
root=tree(repo,recursive=False)
tree(repo,root['erdos'])
for repo in ('1337isnot1337/solved-conjectures','0thernes/unsolved-mathematics','0thernes/unsolved-problems-mega-atlas','0thernes/0thernes-research-archive','0thernes/formal-conjectures'):
    tree(repo)
tree("1337isnot1337/solved-conjectures","research")
names=[]
result['owner_pages']=[]
for i in range(1,10):
    page,entry=get('https://api.github.com/users/0thernes/repos?per_page=100&page='+str(i))
    names.extend(r['name'] for r in page)
    result['owner_pages'].append(dict(entry, count=len(page)))
    if len(page)<100:
        break
result['owner_count']=len(set(names))
result['owner_names_1210']=[x for x in names if '1210' in x]
print(json.dumps(result,ensure_ascii=False,indent=2))

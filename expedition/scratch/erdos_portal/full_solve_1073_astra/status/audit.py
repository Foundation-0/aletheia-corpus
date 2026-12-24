"""One-time live status check. Run in status with timeout -k 5 240 python3 -I -B audit.py."""
from urllib.request import urlopen, Request
import json, re, hashlib, datetime, html
from pathlib import Path
seen = {}
def fetch(url):
    with urlopen(Request(url,headers={"User-Agent":"curl/8.18.0"}),timeout=45) as r:
        a = r.read()
        seen[url] = dict(status=r.status, retrieved=datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds'), nbytes=len(a),sha256=hashlib.sha256(a).hexdigest())
        return a.decode()
def api(url):
    return json.loads(fetch('https://api.github.com/'+url))
e = 'https://www.erdosproblems.com/'
gh = 'https://raw.githubusercontent.com/'
result = {}
for page in ['1073','forum/thread/1073','forum/discuss/1073','forum/thread/1073/proof-claims']:
    a = fetch(e+page)
    result[page] = re.findall(r'(?:Proof claims|Proof expositions|Comments) \(\d+\)',a)
    if page=='1073':
        result['statement']=html.unescape(re.search(r'<div id="content">(.*?)</div>',a,re.S)[1].strip())
reg=fetch(gh+'teorth/erdosproblems/main/data/problems.yaml')
result['registry']=reg.split('- number: "1073"')[1].split('- number: "1074"')[0].strip().splitlines()
fc='FormalConjectures/ErdosProblems/1073.lean'
for repo in ['google-deepmind/formal-conjectures','0thernes/formal-conjectures']:
    buf=fetch(gh+repo+'/main/'+fc)
    result[repo+' placeholder']=('sorry' in buf)
rad='users/0thernes/repos?per_page=100&page='
repos=api(rad+'1')+api(rad+'2')
result['0thernes count']=len(repos)
result['0thernes name or description hits']=[r['name'] for r in repos if re.search(r'1073|factorial|256519',r['name']+' '+str(r['description']),re.I)]
Path('0thernes.tsv').write_text(''.join(f"{r['name']}\t{r['default_branch']}\t{r['pushed_at']}\n" for r in repos))
branches={r['full_name']:r['default_branch'] for r in repos}
trees = ['humanfia/math','1337isnot1337/solved-conjectures']+['0thernes/'+n for n in '0thernes-research-archive unsolved-mathematics open-math-agents formal-conjectures HumanLean god-formal-palomar right2solve unsolved-problems-mega-atlas'.split()]
for repo in trees:
    try:
        b = branches.get(repo,'main')
        base='repos/'+repo+'/git/trees/'
        if repo=='humanfia/math':
            b = next(t['sha'] for t in api(base+b)['tree'] if t['path']=='erdos')
        a=api(base+b+'?recursive=1')
        result[repo]=dict(sha=a['sha'],count=len(a['tree']),truncated=a['truncated'],matches=[t['path'] for t in a['tree'] if re.search(r'(?<!\d)1073(?!\d)|factorial|256519', t['path'], re.I)])
        print(repo,result[repo]['count'], len(result[repo]['matches']),result[repo]['matches'][:8],flush=True)
        if repo.endswith('open-math-agents') and a['truncated']:
            print('First paths', [t['path'] for t in a['tree'] if t['type']=='tree' and t['path'].count('/')<2][:50])
    except Exception as exc:
        result[repo]=f'Error {exc}'
idxs = ['humanfia/math/main/README.md','1337isnot1337/solved-conjectures/main/CONTENTS.md','0thernes/0thernes-research-archive/main/README.md','0thernes/unsolved-mathematics/main/README.md','0thernes/unsolved-problems-mega-atlas/main/README.md']
for idx in idxs:
    try:
        c=fetch(gh+idx)
        result[idx]=[line[:180] for line in c.splitlines() if re.search(r'(?<!\d)1073(?!\d)|256519|factorial',line,re.I)]
    except Exception as exc:
        result[idx]=f'Error {exc}'
result['responses']=seen
Path('metadata.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')

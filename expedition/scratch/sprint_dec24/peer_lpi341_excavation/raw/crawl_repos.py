import concurrent.futures
import json
import re
from pathlib import Path

import requests
from bs4 import BeautifulSoup

raw = Path('raw')
api = 'https://api.github.com'
from_index = ['randall_gh', 'yann_gh', 'galilai_gh']
repos = {row['full_name']:row for file in from_index for row in json.loads((raw / file).read_text()) if row['private'] is False and row.get('visibility','public') == 'public'}
extra = ['fastai/imagenette', 'minyoungg/platonic-rep', 'lucas-maes/le-wm', 'Leon-Leyang/curvature-tuning']
extra_file = raw / 'extra_repos.txt'
if extra_file.exists():
    extra.extend(extra_file.read_text().split())

def get(url):
    return requests.get(url, timeout=(9,20))

def fetch_extra(name):
    try:
        r = get(f'{api}/repos/{name}')
        if r.ok and r.json().get('private') is False:
            return (name, r.json(), r.status_code)
        return (name, None, r.status_code)
    except (ValueError, requests.RequestException) as exc:
        return (name, None, str(exc))

with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
    extras = list(pool.map(fetch_extra, sorted(set(extra)-repos.keys())))
for name, row, status in extras:
    if row:
        repos[row['full_name']] = row
(raw / 'repo_extra_resolution.json').write_text(json.dumps([{'attempted':name,'resolved':row['full_name'] if row else None,'status':status} for name,row,status in extras],indent=2)+'\n')

keys = 'full_name html_url homepage description fork archived default_branch created_at pushed_at'.split()

def examine(task):
    name, kind = task
    url = f'https://github.com/{name}'
    if kind == 'branches':
        ref = url + '/info/refs?service=git-upload-pack'
        try:
            r = get(ref)
            r.raise_for_status()
            if b'# service=git-upload-pack' not in r.content or b'\n0000' not in r.content and not r.content.endswith(b'0000'):
                raise ValueError('unexpected ref advertisement')
            branches = [{'name': branch.decode(),'sha': sha.decode()} for sha, branch in re.findall(rb'(?:[0-9a-f]{4})([0-9a-f]{40}) refs/heads/([^\n\x00 ]+)',r.content)]
            return {'endpoint':ref,'complete':True,'rows':branches}
        except (ValueError, requests.RequestException) as exc:
            return {'endpoint':ref,'complete':False,'error':str(exc)}
    endpoint = url + '/pulls?q=is%3Apr+is%3Aopen'
    rows = {}
    total = None
    try:
        for page in range(1,31):
            address = endpoint + (f'&page={page}' if page>1 else '')
            r = get(address)
            r.raise_for_status()
            soup = BeautifulSoup(r.content,'html.parser')
            script = soup.select_one('script[data-target="react-app.embeddedData"]')
            if not script:
                raise ValueError('missing PR dashboard payload')
            dash = json.loads(script.string)['payload']['repoPullsDashboardContentRoute']
            total = dash['openCount']
            for result in dash.get('results',[]):
                rows[result['number']] = {k:result[k] for k in ('number','title','state','isDraft') if k in result}
                rows[result['number']]['url'] = f'{url}/pull/{result["number"]}'
            if len(rows) == total:
                return {'endpoint':endpoint,'complete':True,'pages':page,'expected':total,'rows':list(rows.values())}
            if not dash.get('results'):
                break
        raise ValueError('public UI count differs from retrieved rows')
    except (KeyError, ValueError, requests.RequestException) as exc:
        ref = f'{api}/repos/{name}/pulls?state=open&per_page=100'
        try:
            while ref:
                r = get(ref)
                r.raise_for_status()
                for result in r.json():
                    rows[result['number']] = {k:result[k] for k in ('number','title','state','draft') if k in result}
                    rows[result['number']]['url'] = result['html_url']
                ref = r.links.get('next',{}).get('url')
            return {'endpoint':endpoint,'fallback':f'{api}/repos/{name}/pulls?state=open&per_page=100','complete':True,'rows':list(rows.values())}
        except (KeyError, ValueError, requests.RequestException) as fallback:
            return {'endpoint':endpoint,'complete':False,'expected':total,'rows':list(rows.values()),'error':str(exc),'fallback_error':str(fallback)}

out = {name:{k:row.get(k) for k in keys} for name,row in sorted(repos.items())}
cache_file = raw / 'repo_census.json'
if cache_file.exists():
    cache = json.loads(cache_file.read_text())
    for name, row in out.items():
        for kind in ('branches','open_prs'):
            prior = cache.get(name,{}).get(kind,{})
            if prior.get('complete'): row[kind] = prior
jobs = [(name,kind) for name in out for kind in ('branches','open_prs') if kind not in out[name]]
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
    for task, res in zip(jobs,pool.map(examine,jobs)):
        name,kind = task
        out[name][kind] = res
cache_file.write_text(json.dumps(out,indent=2)+'\n')
for kind in ('branches','open_prs'):
    print(kind, sum(row[kind]['complete'] for row in out.values()),'/',len(out),'rows',sum(len(row[kind].get('rows',[])) for row in out.values()))
    for name,row in out.items():
        if not row[kind]['complete']: print(name,row[kind])

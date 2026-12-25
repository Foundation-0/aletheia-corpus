import concurrent.futures
import hashlib
import json
import re
from pathlib import Path
from urllib.parse import quote, urlsplit, urlunsplit

import requests

raw=Path('raw')
repos=json.loads((raw/'repo_census.json').read_text())
markdown=['README.md','README.rst','README','readme.md','README.txt','docs/README.md']
url_pattern=re.compile(r'https?://[^\s<>"\]\)]+')

def repo_readme(item):
    name, row = item
    branch=row['default_branch']
    sha=next((b['sha'] for b in row['branches'].get('rows',[]) if b['name']==branch),None)
    result={'repo':row['html_url'],'revision':sha,'attempts':[]}
    if not sha:
        result['state']='no advertised default ref'
        return name,result
    if name=='galilai-group/prh-proof':
        path=raw/'prh_repo/README.md'
        r_url=f'https://raw.githubusercontent.com/{name}/{sha}/README.md'
        content=path.read_bytes()
    else:
        for filename in markdown:
            r_url=f'https://raw.githubusercontent.com/{name}/{sha}/{quote(filename)}'
            try:
                with requests.get(r_url,timeout=(5,10),stream=True) as r:
                    result['attempts'].append({'url':r_url,'status':r.status_code})
                    if r.status_code==404:
                        continue
                    if not r.ok:
                        result['state']='public endpoint limited'
                        return name,result
                    parts=[]
                    size=0
                    for chunk in r.iter_content(chunk_size=65536):
                        size+=len(chunk)
                        if size>800000:
                            result['state']='readme exceeds byte cap'
                            return name,result
                        parts.append(chunk)
                    content=b''.join(parts)
                    break
            except requests.RequestException as e:
                result['attempts'].append({'url':r_url,'error':str(e)})
                result['state']='public request failed'
                return name,result
        else:
            result['state']='no readme at checked paths'
            return name,result
        path=raw/'repo_readmes'/name/filename
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(content)
    links=set()
    text=content.decode(errors='replace')
    for url in url_pattern.findall(text):
        url=url.rstrip('.,:;\x60')
        parts=urlsplit(url)
        host=parts.netloc.lower()
        if host in ('arxiv.org','www.arxiv.org') and re.match(r'^/(abs|html|pdf)/',parts.path):
            aid=parts.path.split('/')[2].removesuffix('.pdf')
            links.add('https://arxiv.org/abs/'+aid)
        elif host in ('huggingface.co','hf.co') and (parts.path.startswith(('/datasets/','/spaces/','/papers/')) or any(x in parts.path for x in ('galilai-group','ylecun','randallbalestriero'))):
            pathbits=parts.path.split('/')
            maxitems=4 if pathbits[1] in ('datasets','spaces') else 3
            links.add(urlunsplit(('https','huggingface.co','/'.join(pathbits[:maxitems]),'','')))
        elif host in ('zenodo.org','www.zenodo.org','doi.org','data.mendeley.com','physionet.org','openreview.net','proceedings.mlr.press','aclanthology.org','papers.nips.cc','paperswithcode.com','kaggle.com','www.kaggle.com','dataverse.harvard.edu'):
            links.add(urlunsplit((parts.scheme,parts.netloc,parts.path,parts.query,'')))
    result.update({'state':'read','url':r_url,'links':sorted(links),'local_path':str(path),'bytes':len(content),'sha256':hashlib.sha256(content).hexdigest()})
    return name,result

with concurrent.futures.ThreadPoolExecutor(max_workers=10) as pool:
    result=dict(pool.map(repo_readme,repos.items()))
(raw/'repo_readme_index.json').write_text(json.dumps(result,indent=2)+'\n')
print('readmes',len(result),'read',sum(r['state']=='read' for r in result.values()),'research links',len({link for r in result.values() for link in r.get('links',[])}))
for name,row in result.items():
    if row['state']!='read': print(name,row['state'])

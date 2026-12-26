import concurrent.futures
import hashlib
import json
import re
from pathlib import Path
from urllib.parse import quote
import requests
raw=Path('raw')
key = 'https://api.github.com/repos/galilai-group/prh-proof'
repo_data=json.loads((raw/'prh_tree').read_text())
sha=repo_data['sha']
# The tree endpoint returns a tree SHA, while the ref advertisement yields the commit SHA.
commit=re.search(rb'([a-f0-9]{40}) refs/heads/main',(raw/'sample_heads').read_bytes())[1].decode()
prh_prefix=f'https://raw.githubusercontent.com/galilai-group/prh-proof/{commit}/'
hfdemo=json.loads((raw/'hf_demo').read_text())
hfprefix=f'https://huggingface.co/spaces/galilai-group/prh_demo/raw/{hfdemo["sha"]}/'
jobs={
 'orcid_randall':'https://pub.orcid.org/v3.0/0000-0002-5692-4187/person',
 'orcid_yann':'https://pub.orcid.org/v3.0/0000-0002-1992-2684/person',
 'ami_correct':'https://amilabs.xyz/', 'kor_feed':'https://cirno.substack.com/feed',
 'kor_archive_html':'https://cirno.substack.com/archive', 'kor_social':'https://x.com/cirnosad/status/2006394514479730765',
 'kor_z_exact':'https://zenodo.org/api/records?q=creators.name%3A%22Korobochka%22&size=25',
 'zen_concept':'https://zenodo.org/api/records/18109460','zen_doi_concept':'https://doi.org/10.5281/zenodo.18109460',
 'rebuttal_abs':'https://arxiv.org/abs/2611.12137', 'rosetta_abs':'https://arxiv.org/abs/2610.09411',
 'le_jepa_abs':'https://arxiv.org/abs/2511.08544', 'platonic_abs':'https://arxiv.org/abs/2405.07987',
 'stable_readme':'https://raw.githubusercontent.com/galilai-group/stable-pretraining/ab836bf/README.md',
 'rosetta_readme':'https://raw.githubusercontent.com/dominik-schnaus/unpaired-rosetta/main/README.md',
 'gh_randall':'https://api.github.com/users/RandallBalestriero','gh_yann':'https://api.github.com/users/ylecun','gh_group':'https://api.github.com/orgs/galilai-group',
 'hf_discussions':'https://huggingface.co/api/spaces/galilai-group/prh_demo/discussions?type=pullRequest&status=open',
}
for owner in ('brownu','CIANLabxBROWNUniv'):
    for kind in ('models','datasets','spaces'):
        jobs[f'{owner}_{kind}']=f'https://huggingface.co/api/{kind}?author={owner}&limit=100'
for asset in hfdemo['datasets']:
    jobs['dataset_cards/'+asset+'.md']=f'https://huggingface.co/datasets/{asset}/raw/main/README.md'
for asset in ['galilai-group/platonic-views-wikipedia-10m','UCSC-VLAA/Recap-DataComp-1B','sentence-transformers/stsb']:
    jobs['dataset_cards/'+asset+'.md']=f'https://huggingface.co/datasets/{asset}/raw/main/README.md'
for row in repo_data['tree']:
    path=row['path']
    if row.get('type')=='blob' and Path(path).suffix.lower() not in ('.png','.webp','.pdf'):
        jobs['prh_repo/'+path]=prh_prefix+quote(path)
for row in hfdemo['siblings']:
    path=row['rfilename']; jobs['prh_space/'+path]=hfprefix+quote(path)

def download(item):
    name, url = item
    try:
        with requests.get(url,timeout=(8,20),stream=True,headers={'Accept':'application/json'} if name.startswith('orcid') else {}) as response:
            status, final = response.status_code,response.url
            if not response.ok:
                return name, {'url':url,'final':final,'status':status}
            parts = []
            size = 0
            for chunk in response.iter_content(chunk_size=65536):
                size += len(chunk)
                if size > 3_000_000:
                    return name, {'url':url,'final':final,'status':status,'size_cap':3000000}
                parts.append(chunk)
            content=b''.join(parts)
            path=raw/name
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_bytes(content)
            return name, {'url':url,'final':final,'status':status,'bytes':size,'sha256':hashlib.sha256(content).hexdigest(),'content_type':response.headers.get('Content-Type'), 'link':response.headers.get('Link')}
    except requests.RequestException as exc:
        return name, {'url':url,'error':str(exc)}

with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
    result=dict(pool.map(download,jobs.items()))
(raw/'nested_fetch.json').write_text(json.dumps(result,indent=2)+'\n')
print('pin',commit,'jobs',len(result),'200',sum(row.get('status')==200 for row in result.values()))
for name,row in result.items():
    if row.get('status')!=200: print(name,row)

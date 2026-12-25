from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re

import requests
from bs4 import BeautifulSoup

raw=Path('raw')
texts=(raw/'arxiv_full_text.txt').read_text()+(raw/'zenodo_pdf.txt').read_text()
ids=set(re.findall(r'arXiv:\s*(\d{4}\.\d{5})',texts,re.I))
ids.update(re.findall(r'arxiv\.org/(?:abs|html)/(\d{4}\.\d{5})',(raw/'randall_home').read_text()))
ids.update(['2405.07987','2611.12137','2502.10297','2304.07193'])

def collect(aid):
    url=f'https://arxiv.org/abs/{aid}'
    try:
        r=requests.get(url,timeout=(8,18))
        result={'url':url,'status':r.status_code,'final':r.url}
        if r.ok:
            s=BeautifulSoup(r.content,'html.parser')
            fields={key:[x['content'] for x in s.select(f'meta[name="citation_{key}"][content]')] for key in ('title','author','date','arxiv_id')}
            result.update(fields)
            result['direct_artifact_links']=sorted({a['href'] for a in s.select('a[href]') if re.match(r'https://(?:github\.com|huggingface\.co|zenodo\.org)/',a['href'])})
        return aid,result
    except requests.RequestException as exc:
        return aid,{'url':url,'error':str(exc)}

with ThreadPoolExecutor(max_workers=6) as pool:
    rows=dict(pool.map(collect, sorted(ids)))
(raw/'cited_arxiv.json').write_text(json.dumps(rows,indent=2)+'\n')
print(len(rows),sum(x.get('status')==200 for x in rows.values()))

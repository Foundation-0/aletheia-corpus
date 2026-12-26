import concurrent.futures
import json
from pathlib import Path
import requests

raw=Path('raw')

def works(author):
    cursor='*'
    rows=[]
    pages=[]
    filters={'author.id':author}
    while cursor:
        r=requests.get('https://api.openalex.org/works',params={'filter':','.join(f'{k}:{v}' for k,v in filters.items()),'per-page':200,'cursor':cursor,'select':'id,doi,display_name,publication_year,type,primary_location'},timeout=(8,20))
        r.raise_for_status()
        data=r.json()
        pages.append({'url':r.url,'status':r.status_code,'rows':len(data['results'])})
        rows.extend(data['results'])
        cursor=data['meta'].get('next_cursor') if data['results'] else None
    out={'pages':pages,'reported_total':data['meta']['count'],'rows':rows}
    (raw/f'works_{author}.json').write_text(json.dumps(out,indent=2)+'\n')
    return author,len(rows),out['reported_total']

def fetch(item):
    name,url=item
    try:
        r=requests.get(url,timeout=(8,18))
        if r.ok: (raw/name).write_bytes(r.content)
        return name,{'url':url,'final':r.url,'status':r.status_code,'bytes':len(r.content),'link':r.headers.get('Link'),'content_type':r.headers.get('Content-Type')}
    except requests.RequestException as e: return name,{'url':url,'error':str(e)}

models=['galilai-group/platonic-captioner-photo','galilai-group/platonic-jepa-wiki-bert-l','galilai-group/platonic-search-photo','galilai-group/platonic-decoder-vqa','galilai-group/platonic-reasoner-physics']
jobs={'hf_real_discussions':'https://huggingface.co/api/spaces/galilai-group/prh_demo/discussions','hf_prh_dataset':'https://huggingface.co/api/datasets/minhuh/prh','hf_recap_dataset':'https://huggingface.co/api/datasets/UCSC-VLAA/Recap-DataComp-1B','hf_recap_tree':'https://huggingface.co/api/datasets/UCSC-VLAA/Recap-DataComp-1B/tree/main','hf_prh_dataset_tree':'https://huggingface.co/api/datasets/minhuh/prh/tree/main','flickr_hub':'https://huggingface.co/api/datasets/nlphuji/flickr30k','msrvtt_hub':'https://huggingface.co/api/datasets/jmhessel/msrvtt','tiny_hf':'https://huggingface.co/api/datasets/roneneldan/TinyStories','dory_blog':'https://research.nvidia.com/labs/nemotron/dory2.0/'}
for model in models: jobs['card_'+model.split('/')[1]]='https://huggingface.co/'+model+'/raw/main/README.md'
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
    publications=[pool.submit(works,key) for key in ['A5047293370','A5001226970']]
    result=dict(pool.map(fetch,jobs.items()))
    for future in publications:
        try: print(future.result())
        except Exception as exc: print(exc)
(raw/'additional_fetch.json').write_text(json.dumps(result,indent=2)+'\n')
for name,row in result.items(): print(name,row.get('status'),row.get('bytes'))

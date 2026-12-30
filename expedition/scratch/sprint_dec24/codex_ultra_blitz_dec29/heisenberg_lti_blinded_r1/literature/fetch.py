from pathlib import Path
from urllib.request import Request,urlopen
from urllib.parse import urlencode
from concurrent.futures import ThreadPoolExecutor
import sys,json,time
d=Path(__file__).resolve().parent
def fetch(pair):
    name, url = pair
    path=d/name
    if path.exists(): return
    try:
        req=Request(url,headers={'User-Agent':'Heisenberg-literature-review/1.0'})
        with urlopen(req,timeout=26) as f:
            a=f.read()
            if name.endswith('.json'): json.loads(a)
            if name.endswith('.pdf') and a[:4]!=b'%PDF': raise ValueError('not a pdf')
            path.write_bytes(a)
            print(name,len(a),url,flush=True)
    except Exception as e: print(name,repr(e),url,flush=True)
def batch(pairs,n=4):
    with ThreadPoolExecutor(n) as pool: list(pool.map(fetch,pairs))
def dc(q,sz=30):
    return 'https://api.datacite.org/dois?'+urlencode({'query':q,'page[size]':sz,'fields[dois]':'titles,published,url','sort':'-created'})
def ze(q):
    return 'https://zenodo.org/api/records?'+urlencode({'q':q,'size':30,'sort':'mostrecent'})
def ax(q):
    return 'https://export.arxiv.org/api/query?'+urlencode({'search_query':q,'max_results':25,'sortBy':'submittedDate','sortOrder':'descending'})
if __name__=='__main__':
    ids='25643657 25526038 25721159 25262294 25025685 24618645 25586773 24872071'.split()
    batch([(i+'.json','https://api.datacite.org/dois/10.5281/zenodo.'+i) for i in ids]+
          [('z'+i+'.json','https://zenodo.org/api/records/'+i) for i in ids]+
          [(i+'.pdf','https://arxiv.org/pdf/'+i) for i in ('2310.05844','2604.01555','2212.03014','2602.12998')]+
          [('sq.json',dc('Heisenberg AND "lower bound" AND square',60)),('sqz.json',ze('Heisenberg AND "lower bound" AND square')),('sqa.xml',ax('all:Heisenberg AND all:"lower bound" AND all:square'))])

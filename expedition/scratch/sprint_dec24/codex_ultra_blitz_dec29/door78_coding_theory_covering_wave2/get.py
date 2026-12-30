from pathlib import Path
from urllib.request import urlopen,Request
import datetime,hashlib,json,sys
def get(k,url):
    path=Path('sources')/k
    if path.exists(): return path.read_bytes()
    with urlopen(Request(url,headers={'User-Agent':'Mozilla/5.0 (compatible; university coding bounds research)'}),timeout=17) as resp:
        b=resp.read()
        d=dict(url=url,final=resp.geturl(),name=k,sha256=hashlib.sha256(b).hexdigest(),utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),status=resp.status,serverDate=resp.headers.get('Date'))
        print(k,len(b),d['final'],b[:75],flush=True)
        path.write_bytes(b)
        path.with_name(k+'.meta.json').write_text(json.dumps(d,indent=2)+'\n')
        return b
if __name__=='__main__':
    for k,url in zip(sys.argv[1::2],sys.argv[2::2]):
        try:get(k,url)
        except Exception as e:print(k,e,flush=True)

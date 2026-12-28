from urllib.request import Request,urlopen
from urllib.error import HTTPError
from pathlib import Path
import hashlib,datetime as dt,json,sys
S=Path('deliverable/evidence/sources.json')
sources=json.loads(S.read_text()) if S.exists() else {}
for name in sys.argv[1:]:
 url='https://aeb.win.tue.nl/codes/'+(name if name!='index' else '')
 if '=' in name: name,url=name.split('=',1)
 now=dt.datetime.now(dt.timezone.utc).isoformat()
 try:f=urlopen(Request(url,headers={'Cache-Control':'no-cache','User-Agent':'Research table audit/1.0'}),timeout=15)
 except HTTPError as err:f=err
 except Exception as e: print(e);continue
 b=f.read()
 rec=dict(url=url,final_url=f.geturl(),utc=now,http=f.status,date_header=f.headers.get('Date'),last_modified=f.headers.get('Last-Modified'),size=len(b),sha256=hashlib.sha256(b).hexdigest())
 sources[name]=rec
 Path('raw/'+name).write_bytes(b)
 S.write_text(json.dumps(sources,indent=2)+'\n')
 print(name,f.status,len(b),flush=True)

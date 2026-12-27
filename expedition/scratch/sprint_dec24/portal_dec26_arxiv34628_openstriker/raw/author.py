import json,subprocess as sp,concurrent.futures as f
from pathlib import Path
def get(r):
 if r['private'] is not False:return
 n=r['name'];u='https://api.github.com/repos/Toolbloxindex/'+n+'/readme'
 p=Path('authors')/n
 s=sp.check_output(['curl','-LsS','--max-time','20','-H','Accept: application/vnd.github.raw+json','-o',str(p)+'.txt','-w','%{response_code}',u]).decode()
 print(n,s)
 return dict(name=n,isPrivate=r['private'],url=u,status=s)
with f.ThreadPoolExecutor(3) as e:Path('authors.json').write_text(json.dumps(list(e.map(get,json.load(open('owner.json')))),indent=1))

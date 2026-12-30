"""Snapshot each changed code file at its pull-request head, without running PR code."""
import subprocess,json,pathlib,concurrent.futures,sys,datetime
root=pathlib.Path(__file__).resolve().parent
def gh(*args):
 return subprocess.check_output(['gh',*args])
repo='unitaryfoundation/qldpc-challenge'
if len(sys.argv)>1:
 root=root/sys.argv[1]
 root.mkdir(exist_ok=True)
 (root/'open.json').write_bytes(gh('pr','list','--repo',repo,'--state','open','--limit','1000','--json','number,title,headRefOid,url,body,updatedAt'))
 (root/'pr-list.txt').write_bytes(gh('pr','list','--repo',repo,'--state','all','--limit','50'))
(root/'time.txt').write_text(datetime.datetime.now(datetime.UTC).isoformat()+'\n')
def read(pr):
 n=pr['number']
 path=root/f'pr-{n}'
 path.mkdir(exist_ok=True)
 files=path/'files.json'
 if not files.exists():
  files.write_bytes(gh('api',f'repos/{repo}/pulls/{n}/files?per_page=100','--jq','[.[]|{filename,status,sha}]'))
 results=[]
 for row in json.loads(files.read_bytes()):
  name=row['filename']
  if name.startswith('codes/') and name.endswith('.json') and row['status']!='removed':
   target=path/pathlib.Path(name).name
   if not target.is_file():
    target.write_bytes(gh('api',f'repos/{repo}/contents/{name}?ref='+pr['headRefOid'],'-H','Accept: application/vnd.github.raw+json'))
   results.append(target.name)
 print(n,results,flush=True)
with concurrent.futures.ThreadPoolExecutor(4) as pool: list(pool.map(read,json.loads((root/'open.json').read_text())))

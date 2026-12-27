from pathlib import Path
import json,subprocess
def get(*cmd):
 return subprocess.check_output(cmd,stderr=subprocess.DEVNULL)
for n in (56,57,12):
 old=json.loads(Path(f'pr{n}.json').read_text())
 repo=old['head']['repo']['full_name']
 def git(*cmd):
  return get('git','-C',f'repo{n}',*cmd).decode().strip()
 sha=git('rev-parse','HEAD')
 def api(url,filename):
  data=get("gh","api",f"repos/{repo}/{url}")
  Path(f"{filename}{n}.json").write_bytes(data)
  return json.loads(data)
 pr=api(f"pulls/{n}","remote")
 c=api(f"commits/{sha}","commit")
 files=api(f"pulls/{n}/files?per_page=100","files")
 if not (pr['head']['sha']==sha==c['sha'] and c['parents'][0]['sha']==old['head']['sha'] and pr['state']=='open'):
  raise RuntimeError('head/parent')
 changes={x['filename']:x['sha'] for x in c['files']}
 actual={name:git('rev-parse','HEAD:'+name) for name in git('diff','--name-only','HEAD^','HEAD').splitlines()}
 if actual!=changes or len(files)!=pr['changed_files']: raise RuntimeError(changes)
 for f in files:
  if f['sha']!=git('rev-parse','HEAD:'+f['filename']):raise RuntimeError(f['filename'])
 diff=get("gh","api","-H","Accept: application/vnd.github.diff",f"repos/{repo}/pulls/{n}")
 Path(f"live{n}.diff").write_bytes(diff)
 if diff.count(b"diff --git ")!=len(files):raise RuntimeError('diff count')
 print(n,sha,len(changes),'commit blobs and',len(files),'PR blobs agree',len(diff),'diff bytes')

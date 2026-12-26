import sys,subprocess,pathlib,json
from pathlib import Path
x, url = sys.argv[1:]
repo,work,owner=('Foundation-0/math0','wt_math0','Foundation-0') if x=='m' else ('1337isnot1337/solved-conjectures','wt_1337','ahrazzle')
def run(*cmd):
 return subprocess.check_output(cmd,text=True).strip()
def git(*args):return run('git','-C',work,*args)
def check(a,b,key):
 if a!=b:raise SystemExit('Mismatch '+key)
def api(path):return json.loads(run('gh','api','repos/'+repo+'/pulls/'+url.split('/')[-1]+path))
p=api('')
check(p['html_url'],url,'URL')
check(p['state'],'open','state')
check(p['base']['repo']['full_name'],repo,'base')
check(p['base']['ref'],'main','base ref')
check(p['head']['repo']['full_name'],owner+'/'+repo.split('/')[1],'fork')
check(p['head']['ref'],git('branch','--show-current'),'branch')
check(p['head']['sha'],git('rev-parse','HEAD'),'head')
check(p['commits'],1,'count')
for field in ['title','body']:
 s=p[field].replace('\r\n','\n').rstrip('\n')
 check(s,Path(x+field+'.md').read_text().rstrip('\n'),field)
 Path(x+'live'+field+'.md').write_text(s+'\n')
check(sorted(f['filename'] for f in api('/files?per_page=100')),sorted(git('diff','--name-only','HEAD^','HEAD').splitlines()),'files')
print(url,p['head']['sha'],p['state'],p['changed_files'],'files','mergeable',p['mergeable'])
subprocess.run(['python3','-I','-B','../../scripts/verify_apros_gate.py','--dupes',x+'livetitle.md',x+'livebody.md'],check=True)
subprocess.run(['python3','-I','-B','audit.py',work,x+'livetitle.md',x+'livebody.md'],check=True)

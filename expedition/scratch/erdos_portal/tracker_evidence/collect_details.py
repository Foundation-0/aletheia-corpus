import json, pathlib, subprocess, concurrent.futures
d=pathlib.Path(__file__).parent
prs={
'Foundation-0/math0':[1,72,73,95,102,158,159,164,165,166,59,127,146,93],
'Foundation-0/incentre-lattices':[106,119,126,128,130,133],
'Foundation-0/ground0':[48,49,50,51],
'Foundation-0/quotient-lp-bounds':[15],
'Foundation-0/covering-min-modulus':[7,11,12],
'Foundation-0/rigid-realizations':[28],
'Foundation-0/continuum':[81,83,84,85],
'Foundation-0/point-charges':[26,43,45],
'0thernes/erdos142-z4-4-exact128-hadamard':[1],
'0thernes/barker-hadamard-frontier':[1],
'google-deepmind/formal-conjectures':[7217,8015,7990,6702,8125],
'Foundation-0/formal-claims-audit':[11],
'1337isnot1337/solved-conjectures':[2580],
'Foundation-0/bi0':[6],
}
def gh(args):
 p=subprocess.run(['gh',*args],capture_output=True,text=True)
 if p.returncode: raise RuntimeError(p.stderr.strip())
 return json.loads(p.stdout)
def collect(task):
 repo,n=task
 name=repo.replace('/','__')+'__'+str(n)
 try:
  v=gh(['pr','view',str(n),'-R',repo,'--json','url,title,state,headRefName,headRefOid,headRepository,headRepositoryOwner,isCrossRepository,body,files,statusCheckRollup,mergeCommit,commits'])
  (d/f'{name}.json').write_text(json.dumps(v))
  owner=v['headRepositoryOwner']['login']; r=v['headRepository']['name']
  hr=owner+'/'+r; sha=v['headRefOid']
  if hr!=repo:
   info=gh(['api','repos/'+hr])
   print('fork',hr,'private=',info['private'],flush=True)
  tree=gh(['api',f'repos/{repo}/git/trees/{sha}?recursive=1'])
  (d/f'{name}_tree.json').write_text(json.dumps(tree))
  print(repo,n,v['state'],sha,len(v['files']),len(v['statusCheckRollup']),flush=True)
 except Exception as e: print(repo,n,'ERROR',e,flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=10) as e: list(e.map(collect,[(r,n) for r,ns in prs.items() for n in ns]))

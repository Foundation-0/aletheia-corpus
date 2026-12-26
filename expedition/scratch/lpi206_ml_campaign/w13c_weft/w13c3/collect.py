import concurrent.futures,json,pathlib,subprocess
p=pathlib.Path(__file__).resolve().parent.parent
pr=json.loads((p/'prs_open.json').read_text())+json.loads((p/'prs_merged.json').read_text())
meta=[json.loads((p/'pr_meta'/f"{x['number']}.json").read_text()) for x in pr]
heads={(x['headRefName'],x['headRefOid']):x['number'] for x in meta}
b=json.loads((p/'w13c2/branches_flat.json').read_text())
repo=p/'weft_repo'
def git(*args):
 q=subprocess.run(['git','-C',str(repo),*args],capture_output=True,text=True,timeout=30)
 return {'returncode':q.returncode,'stdout':q.stdout,'stderr':q.stderr}
def go(x):
 name=x['name'];sha=x['commit']['sha']; match=heads.get((name,sha))
 d={'name':name,'sha':sha,'matched_pr':match}
 if not match:
  d['log']=git('log','--oneline','-n','3',sha)
  d['stat']=git('diff','--stat','0f82f1a31704c83c9ec021d332b0e1d3975422da...'+sha)
  d['files']=git('diff','--name-status','0f82f1a31704c83c9ec021d332b0e1d3975422da...'+sha)
 return d
with concurrent.futures.ThreadPoolExecutor(max_workers=12) as ex: out=list(ex.map(go,b))
(p/'w13c3/branch_evidence.json').write_text(json.dumps(out,indent=2))
print('branches',len(out),'matched exact',sum(x['matched_pr'] is not None for x in out),'unmatched',sum(x['matched_pr'] is None for x in out),'errors',sum(any(x.get(k,{}).get('returncode',0) for k in ['log','stat','files']) for x in out))
with (p/'w13c3/triage_evidence.txt').open('w') as f:
 for x in meta:
  files=x.get('files',[])
  f.write(f"\n#{x['number']} {x['title']}\nHEAD {x.get('headRefOid')}\nFILES "+' | '.join(y['path'] for y in files)+'\nBODY '+(x.get('body') or '').replace('\n',' ')[:1500]+'\n')

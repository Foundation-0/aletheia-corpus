import json,subprocess as sp, pathlib,collections,re,sys
from pathlib import Path
for k in ['mira','sc','fc']:
 def git(*a):return sp.check_output(['git','-C','raw/'+k,*a]).decode()
 def load(what):return sum(json.load(open(f'raw/live/{k}.{what}.json')),[])
 d=Path('deliverable/portal')
 def save(name,data):
  (d/f'{k}_{name}').write_text(data)
 head=git('rev-parse','HEAD').strip()
 print(k,head,flush=True)
 save('main.tsv',git('log','--format=%H%x09%cI%x09%s','--since=2026-12-23T00:00:00Z' if k=='fc' else 'e0a95d728..HEAD' if k=='sc' else 'HEAD'))
 if k=='sc':save('research.tsv',git('log','--format=%H%x09%cI%x09%s','c3103c3ec..origin/research'))
 save('issues.tsv',''.join(f"{r['number']}\t{r['updated_at']}\t{r['title'].strip()}\n" for r in load('issues') if 'pull_request' not in r))
 obj=set()
 for what in ['branches','pulls']:
  rows=[]
  for r in load(what):
   b=what=='branches'
   sha=r['commit' if b else 'head']['sha']
   tag=r['name'] if b else str(r['number'])
   base=head if b else r['base']['sha']
   if k=='sc' and not b and r['base']['ref']=='research':base='origin/research'
   try:mb=git('merge-base',base,sha).strip()
   except sp.CalledProcessError:mb='4b825dc642cb6eb9a060e54bf8d69288fbee4904'
   matches=git('diff','--no-renames','--raw','--no-abbrev',mb,sha).splitlines()
   files=[line.split('\t')[1] for line in matches]
   if not b or k=='fc':
    obj.update(l.split()[3] for l in matches if l.split()[4]!='D' and l.endswith(('.lean','.md','.tex','.py')))
   rows.append([tag,sha,mb,git('log','-1','--format=%cI',sha).strip(),r.get('title',git('log','-1','--format=%s',sha).strip()),len(files),'|'.join(files)])
  save(what+'.tsv',''.join('\t'.join(map(str,row))+'\n' for row in rows))
 if k=='sc':
  obj.update(l.split()[3] for l in git('diff','--no-renames','--raw','--no-abbrev','c3103c3ec','origin/research').splitlines() if l.split()[4]!='D' and l.endswith(('.md','.tex','.lean')))
 print(k,len(obj),flush=True)
 if obj:
  with open('raw/live/'+k+'.objects','w') as f: print(*sorted(obj),sep='\n',file=f)
  sp.run(['git','-C','raw/'+k,'cat-file','--batch-check','--buffer'],input=('\n'.join(sorted(obj))+'\n').encode(),stdout=sp.DEVNULL,env={**__import__('os').environ,'GIT_NO_LAZY_FETCH':'1'})

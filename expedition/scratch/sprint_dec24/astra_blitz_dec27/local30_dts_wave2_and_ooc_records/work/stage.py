from pathlib import Path
import subprocess,itertools,json
from extract import quad
from gen import write
root=Path('deliverable')
data=root/'data'
recipes=root/'construction/recipes'
journal={(n,k):v for k,start,vs in [(5,7,[112,128,145,163,180,196,213,230,249]),(6,5,[118,144,170,196,221,247,273,298,322,351,373]),(7,4,[134,170,208,249,281,317,351,391,430,461,498,523])] for n,v in enumerate(vs,start)}
dec={(n,5):v for n,v in enumerate([161,178,194,211,228,246],10)}|{(12,6):297,(14,6):349,(15,6):372,(12,7):429}
live={(n,5):v for n,v in enumerate([159,175,192,208,225,241],10)}|{(12,6):292,(14,6):342,(15,6):367,(12,7):422,(7,7):242,(4,7):134,(5,6):118,(7,5):109,(9,5):140}
sibling={(n,6):v for n,v in zip([6,7,8,9,10,11,13],[143,169,194,219,245,271,320])}|{(n,7):v for n,v in zip([9,10,11,13,14],[316,350,389,460,497])}
report={(n,8):v for n,v in enumerate([134,187,238,288,339,395,447,497,532,589,604,659,735],3)}|{(n,9):v for n,v in enumerate([181,253,317,386,456,521,585,631,672,746],3)}
def pick():
 selected={}
 for path in sorted(Path('good').iterdir()):
  if path.suffix or not path.stat().st_size or not Path(str(path)+'.l').read_text().startswith('success '):continue
  n,k,m,method,*p=path.name.split('-')
  n,k,m=map(int,[n,k,m])
  prior=min([9999]+[x[(n,k)]for x in (journal,dec,live,sibling,report)if(n,k)in x])
  if method not in ['opt','bp','advance','shuffle']: continue
  if m<prior and ((n,k)not in selected or m<selected[(n,k)][0]):selected[n,k]=(m,path)
 for n,v in [(11,91),(12,91),(13,73),(12,80)]:
  path=Path(f'alg/q{n}.{v}')
  m=int(path.read_text().split('M ')[-1].splitlines()[0]);k=9 if v==91 else 8
  selected[n,k]=(m,path)
 return selected
def make():
 selected=pick()
 files=[]; rec=[];details=[]
 for n,k in sorted(selected,key=lambda x:(x[0]>15,x[1],x[0])):
  m,path=selected[n,k];name=f'n{n}k{k}'
  islift=path.parent.name=='alg'
  s=path.read_text().split('M ')[-1].split('\n',1)[1] if islift else path.read_text()
  a=[list(map(int,l.split()))for l in s.splitlines()]
  if islift:
   v=int(path.suffix[1:])
   (p,v,c,mul,off),b,slope,t=quad(n,v)
   recipe=f'lift {n} {k} {m}\n{p} {v} {c}\n'+' '.join(map(str,b))+'\n'+' '.join(map(str,slope))+'\n'
   details.append(dict(n=n,k=k,p=p,modulus=v,multiplier=mul,translate_before_scaling=-off))
  else:
   details.append(dict(n=n,k=k,parameters=path.name.split('-')[3:]))
   def partial(inds):
    out=f'complete {n} {k} {m}\n'
    for i,row in enumerate(a):
     part=row[:2]+row[-2:] if i in inds else row
     out+=str(len(part))+' '+' '.join(map(str,part))+'\n'
    return out
   for inds in itertools.combinations(range(n),3):
    recipe=partial(inds)
    r=subprocess.run(['./replay'],input=recipe,text=True,capture_output=True,timeout=10)
    if r.returncode==0 and r.stdout==s:break
   else:raise ValueError(path)
  r=subprocess.run(['./replay'],input=recipe,text=True,capture_output=True,timeout=10)
  if r.returncode or r.stdout!=s: raise ValueError((path,r.stdout,r.stderr))
  (recipes/(name+'.txt')).write_text(recipe)
  f=data/(name+'.txt');f.write_text(s);files.append(f)
  prior=min([x[(n,k)]for x in (journal,dec,live,report)if(n,k)in x],default=None)
  total=sum(row[-1]for row in a)
  rec.append(dict(n=n,k=k,scope=m,source_bound=prior,earlier_local=sibling.get((n,k)),total=total,distances=n*k*(k+1)//2,method='lift' if islift else 'complete'))
  print(n,k,m,prior,sibling.get((n,k)),path)
 Path('results.json').write_text(json.dumps(rec,indent=2))
 (root/'construction/parameters.json').write_text(json.dumps(details,indent=2)+'\n')
 (root/'bounds.tsv').write_text('n\tk\tscope\ttotal\tdistances\n'+''.join('\t'.join(str(r[key])for key in ['n','k','scope','total','distances'])+'\n' for r in rec))
 write(files)
if __name__=='__main__':make()

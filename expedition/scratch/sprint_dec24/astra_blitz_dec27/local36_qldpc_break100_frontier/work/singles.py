from morebases import *
from pathlib import Path
import subprocess
def tag(H):
 return tuple(sorted(tuple(sorted(r))for r in H))
def tryrun(H,U,w,id,limit):
 T=[H,U]
 try:f,_,m=expr(T,w)
 except ValueError:return
 if m<3:return
 for a in f.values():
  for i,row in enumerate(a):
   r=dict(row)
   for ss in a[:i]:
    s=dict(ss)
    shared=r.keys()&s.keys()
    if len({tuple(x-y for x,y in zip(r[j],s[j])) for j in shared})<len(shared):return
 p,d={20:(49,13),22:(43,14),24:(40,14)}[w]
 e=[[i,j,*v] for i,r in enumerate(f['X']+f['Z']) for j,v in r]
 h=[w,len(H),len(U),len(e),m,p,d,limit,id,1]
 inp=''.join(' '.join(map(str,r))+'\n' for r in [h,*e])
 Path('temps/'+str(id)+'.json').write_text(json.dumps(spec(T)))
 proc=subprocess.run(['./quick'],input=inp,text=True,capture_output=True)
 print(id,w,p,d,m,proc.returncode,proc.stdout.strip(), 'near',proc.stderr.count(f'failed {d-1} '),flush=True)
 if not proc.returncode:sys.exit()
if __name__=='__main__':
 id=0
 seen=set()
 todo=[]
 for t in (984,154,940):
  T,w=raw(t)
  todo.extend((H,w)for H in T)
 random.seed(812)
 while todo and id<20000:
  H,w=todo.pop(0)
  if tag(H) in seen:continue
  seen.add(tag(H))
  a=list(itertools.islice(bases(H,w),400))
  random.shuffle(a)
  for U in a:
   if tag(U) in seen:continue
   id+=1
   tryrun(H,U,w,id,500)
   todo.append((U,w))
  random.shuffle(todo)

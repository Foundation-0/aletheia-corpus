from fractions import Fraction as F
from math import comb as C,perm as P
from pathlib import Path
import re,html,json
def rows(t):
 t=re.sub('<!--.*?-->|<sup>.*?</sup>','',t,flags=re.S)
 t=re.sub('2<SUP>([0-9]+)</SUP>',lambda m:str(2**int(m[1])),t)
 for line in re.findall(r'<tr>(.*?)</tr>',t,flags=re.I|re.S):
  r=[html.unescape(re.sub(r'<.*?>','',f)).strip() for f in re.findall(r'<t[dh].*?>(.*?)</t[dh]>',line,flags=re.S|re.I)]
  if len(r)>1:yield r
def tables():
 cw={}
 def add(n,d,w,s):
  m=re.fullmatch(r'(\d*)-(\d+)',s)
  if m:a,b=int(m[1] or 0),int(m[2])
  elif s.rstrip('.').isdigit():a=int(s.rstrip('.'));b=a if s.endswith('.') else None
  else:
   if s: print('skip',n,d,w,s)
   return
  if (n,d,w) in cw and cw[n,d,w][0]!=a:print('dupe',n,d,w,cw[n,d,w],s)
  cw[n,d,w]=(a,b)
 t=Path('raw/Andw.html').read_text()
 for sec in t.split('<h1><a name="d')[1:]:
  d=int(sec.split('"')[0])
  for i,part in enumerate(sec.split('<table')[1:]):
   rr=list(rows(part.split('</table>')[0]))
   if not i:
    for r in rr[1:]:
     if r[0].isdigit():
      for w,s in zip(rr[0][1:],r[1:]):add(int(r[0]),d,int(w),s)
   else:
    if rr[0][0]=='n':continue
    w={4:[4,5],6:[4,5,6],8:[5,6,7,8],10:[6,7,8],12:[7,8,12],14:[8,14],16:[9],18:[10]}[d][i-1]
    for r,s in zip(rr[::2],rr[1::2]):
     for n,v in zip(r,s):
      if n.isdigit():add(int(n),d,w,v)
 qary={}
 for q,file in enumerate(('binary','ternary','quaternary','5ary'),2):
  rr=list(rows(Path('raw/'+file+'-1.html').read_text()))
  for r in rr[1:]:
   n=int(r[0].rstrip('ulb'))
   for ds,v in zip(rr[0][2:],r[2:]):
    d=int(ds.removeprefix('d='))
    if q==2:a,*b=map(int,v.split('-'));qary[q,n,d]=(a,b[0] if b else a)
    elif r[0].endswith('lb'):
     b=qary[q,n,d][1];qary[q,n,d]=(b if v=='=' else int(v),b)
    else:qary[q,n,d]=(int(v),int(v))
 return cw,qary
excl={(n,8,7) for n in [*range(37,48),26,52,53,55]} | {(n,10,8) for n in [34,37,56,57,60]} | {(n,10,7) for n in [31,33,55]} | {(n,10,12) for n in [30,31,32]} | {(n,10,11) for n in [29,30]} | {(27,8,8),(39,6,5),(40,6,6)}
def solve(rows):
 m=len(rows);n=len(rows[0])-1
 a=[[F(-v) for v in row[1:]]+[F(i==j) for j in range(m)]+[F(row[0])] for i,row in enumerate(rows)]
 a.append([F(-1)]*n+[F(0)]*m+[F(1)])
 B=list(range(n,n+m))
 while True:
  c=min(range(len(a[-1])-1),key=a[-1].__getitem__);c=None if a[-1][c]>=0 else c
  if c==None:return a[-1][-1],[(i+1,x) for i,x in enumerate(a[-1][n:-1]) if x]
  r=min((row[-1]/row[c],B[i],i) for i,row in enumerate(a[:-1]) if row[c]>0)[2]
  B[r]=c;v=a[r][c];a[r]=[u/v for u in a[r]]
  for i,row in enumerate(a):
   if i!=r and row[c]:
    f=row[c];a[i]=[u-f*v for u,v in zip(row,a[r])]
def J(n,w,k,x):
 return sum((-1)**j*C(k,j)*P(x,k-j)*P(n-2*w+x,k-j)*P(w-x,j)**2 for j in range(k+1))
def K(n,q,k,t):
 return sum((-1)**j*C(t,j)*C(n-t,k-j)*(q-1)**(k-j) for j in range(k+1))
def cwlp(n,d,w):
 return [[J(n,w,k,x) for x in [w,*range(w-d//2+1)]] for k in range(1,w+1)]
def qlp(n,d,q):
 return [[K(n,q,k,x) for x in [0,*range(d,n+1)]] for k in range(1,n+1)]
if __name__=='__main__':
 cw,qa=tables()
 print(len(cw),len(excl),len(qa))
 for (n,d,w),(a,b) in sorted(cw.items()):
  if (n,d,w) in excl or not b or a==b:continue
  v,u=solve(cwlp(n,d,w))
  if int(v)<b:print('cw',n,d,w,b,v,u)
 for (q,n,d),(a,b) in sorted(qa.items()):
  if a==b:continue
  v,u=solve(qlp(n,d,q))
  if int(v)<b:print('q',q,n,d,b,v,u)
  if (q,n-1,d) in qa and qa[q,n-1,d][1]*q<b:print('short',q,n,d,b,qa[q,n-1,d][1]*q)

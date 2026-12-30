import itertools as it, json
from pathlib import Path
def inverse(p):
 r=[0]*len(p)
 for i,j in enumerate(p):r[j]=i
 return r
def candidate(r):
 def m(x,y):
  i,j=divmod(x,15);k,l=divmod(y,15)
  return ((i+k)%6)*15+(j+pow(r,i,15)*l)%15
 return [[m(x,y) for y in range(90)] for x in range(90)]
def perms(m,a,b):
 return [[m[u][i] for i in range(90)] for u in a],[[m[i][v] for i in range(90)] for v in b]
def norm(a):
 u,v,w=a
 p=inverse(u)
 return [[p[k] for k in z] for z in [v,w]]
def dual(p):
 return tuple([inverse(u) for u in part] for part in p[::-1])
def rows(p):
 a,b=p
 return [sorted([u[i] for u in a]+[90+u[i] for u in b]) for i in range(90)]
def match(a,b):
 for sw,rev in it.product((False,True),repeat=2):
  y=dual(b) if rev else b
  if sw:y=y[::-1]
  for x,z in it.product(it.permutations(y[0]),it.permutations(y[1])):
   pairs=list(zip(a[0][1:]+a[1][1:],norm(x)+norm(z)))
   def test(root):
    seq=[0];eq={0:root}
    for i in seq:
     for p,q in pairs:
      s,t=p[i],q[eq[i]]
      if s in eq:
       if eq[s]!=t:return
      else:seq.append(s);eq[s]=t
    if len(seq)!=90 or len(set(eq.values()))!=90:return
    return [eq[i] for i in range(90)]
   for root in range(90):
    eq=test(root)
    if eq is None: continue
    # Map corresponding data block, before applying swap on target.
    dp=[(int(sw)^j)*90+l[0][eq[i]] for j,l in enumerate((x,z)) for i in range(90)]
    cp=[eq,[z[0][x[0][eq[i]]] for i in range(90)]]
    for j in range(2):
     ra=rows(dual(a) if j else a)
     rb=rows(dual(b) if j^rev else b)
     if any(sorted(dp[q] for q in ra[i])!=rb[cp[j][i]] for i in range(90)):raise ValueError('bad match')
    return dict(sw=sw,rev=rev,e=eq,dp=dp,cp=cp,relativeA=[y[0].index(i) for i in x],relativeB=[y[1].index(z0) for z0 in z])
def main():
 for r,t,h in [(4,[0,16,62],[0,2,61]),(11,[0,1,38],[0,19,48])]:
  a=perms(candidate(r),t,h)
  c=json.loads(Path('../../results/codes',('180-12-12' if r==4 else '180-12-12-b')+'.json').read_text())
  if c['hx']!=rows(a) or c['hz']!=rows(dual(a)):raise ValueError('candidate rows')
  for i,u,v in [(5,[6,13],[11,62]),(6,[6,38],[23,72]),(7,[2,24],[27,40])]:
   q=json.loads(Path(f'group{i}.txt').read_text())
   b=perms(q,[0]+[j-1 for j in u],[0]+[j-1 for j in v])
   # Published 2BGA.gap uses inverse monomials as row action.
   b=dual(b)[::-1]
   ans=match(a,b)
   print(r,i,ans and [ans['sw'],ans['rev'],ans['relativeA'],ans['relativeB'],ans['e'][0]])
   if ans:Path(f'iso-{r}-{i}.json').write_text(json.dumps(ans))
if __name__=='__main__':main()

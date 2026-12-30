from templates import *
def solve_diag(order,eq,g):
 n=len(order)
 A=[]
 for a,b,c,d in eq:
  t=[0]*n;t[a]=t[d]=1;t[b]=t[c]=-1;A.append(t)
 for i in g:
  t=[0]*n;t[i]=1;A.append(t)
 # Integer row and column Euclidean reduction. C starts as identity and
 # stores basis vectors by column. A pivot need not divide later pivots.
 C=[[int(i==j) for j in range(n)] for i in range(n)]
 for k in range(n):
  while True:
   entry=min(((abs(v),i,j) for i in range(k,len(A))for j,v in enumerate(A[i]) if j>=k and v),default=None)
   if entry is None:
    return [(abs(A[i][i]) if i<k else 0,v) for i,v in enumerate(C) if i>=k or abs(A[i][i])!=1]
   _,i,j=entry;A[k],A[i]=A[i],A[k]
   C[k],C[j]=C[j],C[k]
   for t in A:t[k],t[j]=t[j],t[k]
   done=True
   for i in range(k+1,len(A)):
    v=A[i][k]//A[k][k]
    if v:A[i]=[u-v*b for u,b in zip(A[i],A[k])]
    if A[i][k]:done=False
   if not done: continue
   for j in range(k+1,n):
    v=A[k][j]//A[k][k]
    if v:
     C[j]=[u-v*b for u,b in zip(C[j],C[k])]
     for t in A:t[j]-=v*t[k]
    if A[k][j]:done=False
   if done:break
 return [(abs(A[i][i]),v) for i,v in enumerate(C) if abs(A[i][i])!=1]

def get_more():
 for x in csv.DictReader(open('results/inventory/board.csv')):
  if x['code_type']!='CSS' or x['source']!='main' or int(x['w'])>8 or int(x['d'])<7 or int(x['n'])>550:continue
  doc=json.load(open('.work/main/codes/'+x['slug']+'.json'))
  f=template(doc)
  if not f: continue
  p,L,mx,mz,rows=f
  if L>25 or mx!=mz or L<=2*mx or len(rows)>20:continue
  ix,eq=pairs(f)
  out=solve(ix,eq,gauge(ix,L))
  if not out:out=solve_diag(ix,eq,gauge(ix,L))
  elif doc.get('family')=='pair-partition-cpm' and int(x['d'])>=8:continue
  else:out=[(0,b)for b in out]
  yield x,f,ix,eq,out
if __name__=='__main__':
 for x,f,ix,eq,out in get_more():
  p,L,mx,mz,rows=f
  print(x['slug'],x['w'],f'{mx}x{L}',p,[a for a,v in out])

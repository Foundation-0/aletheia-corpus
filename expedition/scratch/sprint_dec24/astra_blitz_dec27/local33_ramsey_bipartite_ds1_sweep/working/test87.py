exec(open('hit.py').read().replace("print([(i,j)","E=set([(i,j)"))
x=[[-1,0,0,1,1,2,2],[0,-1,0,0,1,3,1],[0,0,-1,1,0,0,3],[1,0,1,-1,1,1,0],[1,1,0,1,-1,0,1],[2,3,0,1,0,-1,0],[2,1,3,0,1,0,-1]]
F={tuple(sorted((3*i%17,3*j%17))) for i,j in E}
def col(i,j):
 if i==j:return 'x'
 if i>j:return col(j,i)
 u,v=i//5,j//5
 r,s=i%5,j%5
 if u==v or v==17:return str(x[r if u<17 else 5][s if v<17 else 5+s])
 if r==s==0 and (u,v) in E:return '0'
 if r==s==1 and (u,v) in F:return '0'
 if r==s==2 and (u,v) in F:return '1'
 return '2' if u in a[v] else '3'
for c in '0123':
 b=[{j for j in range(87) if col(i,j)==c} for i in range(87)]
 a0=[]
 for i,j in combinations(range(87),2):
  if c in '01':
   if len(b[i]&b[j])>=2:a0.append((i,j,b[i]&b[j]))
  elif j in b[i]:
   for k,l in combinations(b[i]&b[j],2):
    if l in b[k]:a0.append((i,j,k,l))
 print(c,len(a0),a0[:5])
open('deliverable/double.txt','w').write(''.join(''.join(col(i,j) for j in range(87))+'\n' for i in range(87)))

exec(open('hit.py').read().replace("print([(i,j)","E=set([(i,j)"))
A=[set() for _ in range(52)]
def add(i,j):
 A[i].add(j);A[j].add(i)
for i in range(17):
 add(3*i,51)
 for r,s in combinations(range(3),2):add(3*i+r,3*i+s)
for i,j in E:
 add(3*i+1,3*j+1); add((3*i%17)*3+2,(3*j%17)*3+2)
print('C4',[(i,j) for i,j in combinations(range(52),2) if len(A[i]&A[j])>=2])
def col(i,j):
 if i==j:return 'x'
 if i in A[j]:return '2'
 if j==51 or i==51:return str(min(i,j)%3-1)
 return '0' if i//3 in a[j//3] else '1'
for k in ['0','1']:
 print(k,sum(all(col(i,j)==k for i,j in combinations(x,2)) for x in combinations(range(52),4)))
open('deliverable/square.txt','w').write(''.join(''.join(col(i,j) for j in range(52))+'\n' for i in range(52)))

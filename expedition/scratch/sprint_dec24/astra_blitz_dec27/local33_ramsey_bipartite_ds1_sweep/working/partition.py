from itertools import combinations
p={i*i%17 for i in range(1,17)}
f=lambda i,j:(i-j)%17 in p
tri=[(i,j,k) for i,j,k in combinations(range(17),3) if f(i,j)==f(j,k)==f(i,k)]
def cost(S):
 s=set(S)
 return sum(all((v in s)==f(i,j) for v in (i,j,k))for i,j,k in tri)
print(min((cost(s),s) for s in combinations(range(17),8)))

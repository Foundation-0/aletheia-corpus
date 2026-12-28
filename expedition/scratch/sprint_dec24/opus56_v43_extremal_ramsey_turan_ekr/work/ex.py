import random
from itertools import combinations
def c4free(n,es):
    a=[0]*n
    for i,j in es: a[i]|=1<<j; a[j]|=1<<i
    return all(bin(a[i]&a[j]).count('1')<=1 for i,j in combinations(range(n),2))
random.seed(1)
for n,t in((8,11),(10,16)):
    while True:
        ps=list(combinations(range(n),2)); random.shuffle(ps); es=[]
        for p in ps:
            if c4free(n,es+[p]): es.append(p)
        if len(es)>=t: print(n,sorted(es)); break
pol=[(i,j) for i in range(7) for j in range(i+1,7) if (i+j)%7 in(0,1,3)]
print(len(pol),c4free(7,pol),pol)

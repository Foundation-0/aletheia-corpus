exec(open('explore.py').read().split('for m in range(0,10)')[0])
import sys
for m in (2,3,4,5):
    N=1<<m;T=table(m);bad=0;cnt=0
    for a in range(1,N+1):
        for v in range(1,N+1):
            if v==T[a][1]: continue
            o=T[a][1];T[a][1]=v;cnt+=1
            R=range(1,N+1)
            if all(T[x][T[y][z]]==T[T[x][y]][T[x][z]] for x in R for y in R for z in R): bad+=1
            T[a][1]=o
    print(m,cnt,"survivors",bad)

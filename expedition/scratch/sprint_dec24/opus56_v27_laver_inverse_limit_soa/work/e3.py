exec(open('work/explore.py').read().split("K=int")[0])
Mx={}
for m in range(1,14):
    R=comp(m); Mx[m]={format(a,'0%db'%m) for a in range(1<<m) if len(R[a])==1<<(m-bin(a).count('1'))}
for m in range(3,9):
    print(m,'00:',sorted(x for x in Mx[m] if x[:2]=='00'))
# i: 01x in M iff 0x in M ?
print([all((('01'+x[1:]) in Mx[m+1])==(x in Mx[m]) for x in (format(a,'0%db'%m) for a in range(1<<(m-1)))) for m in range(1,13)])
import re
# single-run analysis: 0^s 1^r 0^t
for r in range(1,5):
    for t in range(0,8):
        s=0
        while s+r+t<13 and '0'*(s+1)+'1'*r+'0'*t in Mx[s+1+r+t]: s+=1
        print((r,t,s,'cap' if s+r+t>=13 else ''),end=' ')
    print()

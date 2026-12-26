"""Private record for finite colouring calculations. Run from this directory."""
from pathlib import Path
from math import isqrt
from itertools import combinations
from collections import Counter
def need(ok):
    if not ok:
        raise AssertionError('replay discrepancy')
def wordcheck(w,k):
    n=len(w)
    need(len(set(w))==k)
    hist=Counter(len(set(w[i:j+1:(j-i)//3])) for i,j in combinations(range(n),2) if (j-i)%3==0)
    need(min(hist)>=3)
    print(n,k,hist)

wordcheck('001210210122',3)
for k,n in [(4,22),(5,35),(6,53)]:
    w=''.join(Path(f'k{k}_N{n}.txt').read_text().split())
    need(len(w)==n)
    wordcheck(w,k)
seed=''.join(Path('seed97').read_text().split())
for v in '15':
    w=list(seed+'4')
    w[70],w[79],w[88],w[89]=v,'4','6','2'
    wordcheck(w,8)
    need(''.join(w) in Path('i4').read_text())
for k,p,m in [(11,71,7),(16,113,7),(20,181,9),(26,443,17),(30,991,33),(48,3217,67),(102,21727,213)]:
    need(not any(p%q==0 for q in range(2,isqrt(p)+1)))
    w=[pow(t,m,p) for t in range(p)]
    need(all(len({w[(x+i)%p] for i in range(4)})>=3 for x in range(p)))
    if p!=71:
        need(len({w[s] for s in (-1,1,2,3)})==4)
        w[0]=1
    need(len(set(w))==k)
    print(p,k)
u=4
for k,n in [(3,12),(4,22),(6,53),(8,98),(11,213),(16,339),(20,543),(26,1329),(30,2973),(48,9651),(102,65181),(240,112595)]:
    need(4**6*k**13<=3**13*u**6)
    u=n
need(u>=4*21727 and 102**13>21727**6 and 102**41<21727**19)
print('all checks passed')

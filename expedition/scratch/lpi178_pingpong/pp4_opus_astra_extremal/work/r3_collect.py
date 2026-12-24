import json, glob, re
from itertools import combinations
k=7; K=42; N=182
def base(n): return 3*n//13 - (1 if n%26 in (5,9,13) else 0)
def extra(n): return {5:36,9:28,13:22,17:14,21:8}.get(n%26,0)
def loads(cols):
    out=[]
    for c in (0,1):
        for i,j in combinations(range(2*k),2):
            out.append(sum(1 for m in cols if ((m>>i)&1)==1-c and ((m>>j)&1)==1-c))
    return out
def ok(n,cols):
    L=loads(cols); a=base(n)
    return len(cols)==n and sum(L)==n*K and sum(max(0,x-a-1) for x in L)==extra(n) and all(a<=x<=a+2 for x in L)
seeds={}
for f in glob.glob('r3_7_*.json'):
    n=int(re.findall(r'_(\d+)\.json',f)[0]); seeds[n]=json.load(open(f))
sym=json.load(open('../scratch_r1/k7_sym.json'))
for s,v in sym.items():
    n=int(s)
    if n not in seeds and v.get('cols'):
        seeds[n]=[sum(1<<int(ch,16) for ch in c) for c in v['cols']]
good={n:c for n,c in seeds.items() if ok(n,c)}
bad=[n for n in seeds if n not in good]
print('good',sorted(good),'bad',bad,'missing',[n for n in range(14,40) if n not in good])
json.dump({str(n):good[n] for n in sorted(good)},open('r3_k7_seeds.json','w'))

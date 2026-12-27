from fractions import Fraction as F
import sys,json
sys.path.insert(0,'deliverable')
from energy import crossover
m=json.load(open("deliverable/RESULTS.json"))["energy"]
s=json.load(open("deliverable/STRESS.json"))
def ext(ri,h):
    return crossover([F(r[1]+r[2]-sum(r[11:16])-h*r[15])-F(ri*897*(r[14]+r[15]),3600) for r in m['coeff']])
def root(i):
    return 'none' if 'interior' in i else f"{i['root_trillionths'][1]/1e10:.7f}%"
def row(*a):
    print('| '+' | '.join(map(str,a))+' |')
print('''# Switching comparison

One unit is one edge driving one unit load. The encoder plus core is E, the tagged core alone is D, the synchronous baseline is B, the clock-gated design is G and its externally flagged variant is F. Compare E with B and G for plain inputs. Compare D with F to give both implementations metadata. D/G also shows the effect of charging detection to the clocked side only.

## Crossover by clock tree and integrated clock gate cost

A threshold is a tie. Strict wins require higher zero probability. Values are rounded for display. Each exact threshold is the unique root in (0,1) defined below. None means no strict win at any probability. At zero tree and h = 1, D and F tie on an all-zero stream.

| Tree | h | E/B | E/G | D/B | D/F | D/G |
|---|---|---|---|---|---|---|''')
for k,v in m["thresholds"].items():
    ri,h=map(int,k.split('/'))
    row(f'{ri}%',h,*map(root,v),root(ext(ri,h)))
print('''
For coefficient tuple (a,b,c,d), solve a + b u + c u² + d u³ = 0 for positive u, then p* = u/(1+u). The table gives the exact roots for h = 1. RESULTS.json supplies all nine settings for E/B, E/G, D/B and D/F, including integer brackets in trillionths of p. D/G follows by subtracting G from D in the same raw coefficients. Every crossing has one sign change and opposite endpoint signs.

| Tree | Ratio | (a,b,c,d) |
|---|---|---|''')
for ri in (0,25,50):
    v=m['thresholds'][f'{ri}/1']+[ext(ri,1)]
    for name,i in zip(('E/B','E/G','D/B','D/F','D/G'),v):
        if 'interior' not in i:row(f'{ri}%',name,tuple(i['polynomial']))
print('''
## Ratios by workload

The first eight rows give the probability of a paired zero. The other rows are traces. These are weighted transitions per slot divided by the corresponding clocked cost, with h = 1. Values below one favor clockless operation.
''')
for ri in (0,25,50):
    print(f'### Clock tree at {ri}%\n')
    row('Workload','E/B','E/G','D/B','D/F','D/G')
    row(*(['---']*6))
    for k,t in list(m['sweep'].items())+[(k,m[k]['table'])for k in ['small','quantized','sensor']]:
        v=list(map(F,t[f'{ri}/1']))
        row(k+'%' if k.isdigit() else k,*[f'{float(r):.4f}' for r in v[5:]+[v[1]/v[3]]])
    print()
print('''## Exact ratios at 25% tree and h = 1

| Workload | E/B | E/G | D/B | D/F | D/G |
|---|---|---|---|---|---|''')
for k,t in list(m['sweep'].items())+[(k,m[k]['table'])for k in ['small','quantized','sensor']]:
    v=list(map(F,t['25/1']))
    row(k+'%' if k.isdigit() else k,*v[5:],v[1]/v[3])
print('''
## Independent activation and weight masks

Here p is the probability for **each** operand. A fraction 1 minus (1 minus p)² of slots have a zero product before the two extra drain slots. The table reports cost per slot at 25% tree and h = 1. The finite trace and the paired-zero model answer different questions.

| p | E | D | B | G | F |
|---|---|---|---|---|---|''')
for k,v in s['independent'].items():
    row(k+'%',*[f'{float(F(x)):.3f}' for x in v])

import sys; sys.dont_write_bytecode=True; sys.path.insert(0,'../deliverable')
from bench import *; from flow import *; import energy as en
from fractions import Fraction as F
nl=load('proof_tile'); b=Bench('../work/sim',nl); ld=loads(nl)
for t,_,ins,_ in nl['cells']:
    if t in ('NOR3','NOR4'):
        for x in ins: ld[x]+=1
sinks={}  # enable/clock pins
for t,i,ins,_ in nl['cells']:
    if t in ('DLAT','DFF','DFFN','SAFF'): sinks.setdefault(ins[1],[]).append(i)
    if t=='SAFF': ld[ins[1]]-=1
c2out={o[0] for t,_,_,o in nl['cells'] if t=='C2'}
data=lambda i: ('u_dp' in i or '.u_z' in i)
drv={o:(t,i) for t,i,_,outs in nl['cells'] for o in outs}
def group(x):
    if x not in drv: return 'port'
    t,i=drv[x]
    if i.startswith('u_v.'): return 'ver'
    if i.startswith('u_c.'): return 'cap'
    if 'u_dp' in i or i.startswith('u_p.u_z'): return 'dp'
    if 'u_ctl' in i: return 'ctl'
    if '.u_en' in i: return 'ctl'
    if '.up[' in i: return 'up'
    return 'reg'
def charge(raw,setl):
    out={}
    for x,k in b.ids.items():
        if x in('0','1') or isinstance(x,str): continue
        g=group(x); c=setl[k] if g in('dp',) or (g=='reg') or (g=='port') and x in inp else raw[k]
        e=out.setdefault(g,[0,0]); e[0]+=c*ld[x]+(6*c if x in c2out else 0); e[1]+=raw[k]*len(sinks.get(x,()))
    return out
inp=set(nl['ports']['a'][1]+nl['ports']['b'][1])
from random import Random
st=en.dense_stream()
def runS(rows,what,w=4,seed=1):
    # rows: list of (a list), b list
    A,B=rows; n=len(A);T=len(B); rng=Random(seed)
    r=[rng.sample(range(31),w) for _ in range(n)]
    line=f"S {n} {T} {w} "+" ".join(map(str,B))+" "+" ".join(str(x) for a in A for x in a)+" "+" ".join(str(x) for a in r for x in a)
    o=b.run([line,"U",f"R {what} 1 1","N"])
    d=dict(zip(FIELDS,map(int,o[0].split()))); return d,charge(list(map(int,o[1].split())),list(map(int,o[2].split())))
rng=Random(3)
T=40
A=[[en.pack([rng.randint(1,255) for _ in range(8)]) for _ in range(T)] for _ in range(1)]
B=[en.pack([rng.randint(1,255) for _ in range(8)]) for _ in range(T)]
for nm,(a,bb) in {'dense':(A,B),'zero':(A,[0]*T),'zero2':(A,[0]*(T+1))}.items():
    if nm=='zero2': a=[a[0]+[5]]
    d,c=runS((a,bb),1); print(nm,d['wrong'],d['hang'],c)
d,c=runS(([[x for x in A[0][:8]] for _ in range(6)],B[:8]),11); print(d,c)
d,c=runS(([[x for x in A[0][:8]] for _ in range(6)],B[:8]),10); print(d['adds'],d['doubles'],c['ver'],c['port'], (c['ver'][0]+c['port'][0])/(d['adds']+d['doubles']), d['t_verify']/1000/(d['adds']+d['doubles']))

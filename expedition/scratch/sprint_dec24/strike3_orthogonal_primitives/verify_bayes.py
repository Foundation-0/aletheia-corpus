"""Independent CPU audit of the exact Bayes policy. No torch import."""
import json,random,hashlib,math
from pathlib import Path
import numpy as np
from fractions import Fraction
def entropy(p):
    return -(p*np.log2(p)+(1-p)*np.log2(1-p))
def direct(world,prob,y):
    marginal=prob@world
    conditional=0
    for v in np.unique(y):
        keep=y==v
        mass=prob[keep].sum()
        conditional+=mass*entropy((prob[keep]@world[keep])/mass)
    return entropy(marginal)-conditional
def score(r):
    seed=r['seed']
    cuts=r['deck']=='cuts'
    gen=random.Random(seed)
    indices=[range(k) for k in range(1,31)] if cuts else [gen.sample(range(31),15) for _ in range(128)]
    rows=np.zeros((len(indices),31),dtype=np.int64)
    for a,s in enumerate(indices): rows[a,list(s)]=1
    assert hashlib.sha256(rows.tobytes()).hexdigest()==r['deck_sha']
    u=np.repeat(np.arange(31),1024)
    bits=(np.arange(len(u))[:,None]>>np.arange(10))&1
    likelihood=.05+.90*np.hstack((bits,rows.T[u]))
    p=np.full(len(u),1/len(u))
    # Direct MI in the full joint, with the first-index rule for numerical ties.
    target=direct(likelihood,p,u)
    reverse=direct(likelihood,p,bits[:,0])
    sham=direct(likelihood,p,30-u)
    world=entropy(p@likelihood)-p@entropy(likelihood)
    choices=[np.where(abs(mi.max()-mi)<1e-11)[0].tolist() for mi in (target,reverse,sham,world)]
    assert choices[0]==choices[2] and choices[1]==[0] and choices[3]==list(range(10))
    assert choices[0][0]==(24 if cuts else 10)
    # Sum MAP leaf mass via scalar recursion, keeping all tied actions in order.
    signs=2*rows-1
    def visit(w,j):
        if not j: return w.max().item()
        a=np.abs(signs@w).argmin()
        return visit(w*(1+18*rows[a]),j-1)+visit(w*(19-18*rows[a]),j-1)
    assert [visit(np.ones(31,dtype=np.int64),10),31*20**10]==r['exact']
    # Ten binary reports with a uniform prior, half-credit on an exact tie.
    exact_bit=sum(math.comb(10,k)*19**k*(2 if k>5 else 1) for k in range(5,11))
    return dict(seed=seed,deck=r['deck'],worlds=len(u),first_actions=[a[0] for a in choices],
        ties=[len(a) for a in choices],first_MI_bits=[float(mi.max()) for mi in (target,reverse,sham,world)],
        leaf_sum_verified=True,bit_MAP_exact=str(Fraction(exact_bit,2*20**10)))
if __name__=='__main__':
    items=[r for p in Path('.').glob('parsed_*.json') for r in json.loads(p.read_text()) if r['kind']=='A']
    assert len(items)==6
    out=dict(order=['target','bit0','sham','world'],direct=[score(r) for r in items])
    Path('bayes_audit.json').write_text(json.dumps(out,indent=2)+'\n')

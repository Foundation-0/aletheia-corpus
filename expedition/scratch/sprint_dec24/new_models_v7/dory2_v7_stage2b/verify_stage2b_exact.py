"""Standalone CPU checks for the production acceptance rule, packer and A3."""
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import torch
from policy import pointer, accept
from codec import Packed, dynamic


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def test_prefix():
    # A small exact recurrent oracle. Each transition depends on all live
    # cache planes. Snapshots retain only the live prefix of the append log.
    def step(state, token):
        gdp, conv, kv = state
        z = token
        for lp in range(4):
            z = (z*7 + sum(r[lp] for r in kv) + gdp[lp] + sum(conv[lp])) % 97
            gdp = gdp[:lp]+((gdp[lp]*3+z)%53,)+gdp[lp+1:]
            conv = conv[:lp]+(conv[lp][1:]+(z,),)+conv[lp+1:]
        return (gdp,conv,kv+[gdp]), z%3
    cases = 0
    for k in (2,3,4):
        for proposal in product(range(3), repeat=k):
            for seed in range(3):
                base = ((seed,)*4, ((0,0,0),)*4, [])
                hist, pred = [], []
                state = base
                for token in (seed, *proposal):
                    state, y = step(state, token)
                    hist.append(state[:2])
                    pred.append(y)
                for left in range(1,k+2):
                    out,n = accept(proposal, pred, left)
                    ref, prev, ids = base, seed, []
                    for _ in range(len(out)):
                        ref,prev = step(ref, prev)
                        ids.append(prev)
                    live = (*hist[len(out)-1], state[2][:len(out)])
                    require(ids == out and ref == live, 'rollback')
                    require(list(proposal[:n])==ids[:n], 'bad acceptance')
                    require(len(out)==min(n+1,left) and
                            (n==k or n==left or ids[n]!=proposal[n]),'first rejection')
                    cases += 1
    require(pointer([1,2,3,1,2],4)==([3,1,2,3],True), 'pointer')
    return cases


def test_codec():
    w = torch.randn(32,256)
    w[:,::9] = 0
    w[0,:] = 0
    x = torch.randn(64,256).relu().square()
    x[:,3] = 0
    x[0] = 0
    x[1,0] = 2048
    for alpha in (.5,.75):
        s = x.square().mean(0).sqrt().pow(alpha)
        s = torch.where(s>0,s,1.)
        require(torch.allclose((x.double()/s)@(w.double()*s).T,x.double()@w.double().T,
                               atol=1e-10,rtol=1e-12),'absorption')
        for group,bits,sym in ((64,4,False),(128,4,False),(128,4,True),(256,8,True)):
            mod = Packed(w,s,bits,group,sym,True)
            require((mod.weight[w==0]==0).all(),'weight zeros')
            require(mod.codes.numel()*8==w.numel()*bits,'code size')
            require(torch.isfinite(mod(x.bfloat16())).all(),'linear')
            if bits==4 and not sym:
                q = torch.stack((mod.codes%16,mod.codes//16),-1).reshape(-1,group)
                ref = ((q.float()-mod.zp.reshape(-1,1))*mod.scales.reshape(-1,1)).reshape_as(w)
                require(torch.equal(ref.bfloat16(),mod.weight),'unpack')
    y = dynamic(x)
    require((y[x==0]==0).all() and y[1,0]==2048, 'A3 zeros/spikes')
    require(((x-y).abs()<=x.abs().amax(-1,True)/254+1e-5).all(), 'A3 row error')
    changes = {}
    for size in (16,256,1024):
        v = torch.randn(size,256).relu().square()
        a = dynamic(v) @ w.T
        v[size//2:] *= 1024
        b = dynamic(v) @ w.T
        require(not torch.equal(a,b),'inactive suffix')
        changes[size] = int((a[:size//2].view(torch.int32)!=b[:size//2].view(torch.int32)).sum())
        require(changes[size]==0, 'A3 causality')
    return changes


if __name__=='__main__':
    torch.set_num_threads(1)
    torch.manual_seed(353)
    print(json.dumps(dict(cases=test_prefix(), a3_changes=test_codec(), status='PASS'), sort_keys=True))

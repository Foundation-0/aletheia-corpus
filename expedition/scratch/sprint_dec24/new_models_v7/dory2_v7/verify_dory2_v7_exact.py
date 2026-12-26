"""Deterministic CPU checks. No asserts, including under -O."""
import json
import math
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import torch
from crystalspec_v7_gate import exit_two, fisher, halfshift_pointer, verify_prefix
from wy_gdp_lowering import sequential, triangle, wy
from quantize_dory2_v7_sq4_a3 import a3, fwht8, pack, unpack


def require(ok, name):
    if not ok:
        raise RuntimeError(name)


def check_wy(dtype,tol):
    def sample(*dims):
        return torch.randn(96,*dims,dtype=dtype)
    ref = got = sample(64,32)
    worst = 0.
    for i in range(64):
        k = torch.randn(8,64,3,dtype=dtype).repeat_interleave(12,0)
        if i % 4 == 0:
            k[...,2] = -k[...,0]
        k *= torch.rsqrt(k.square().sum(-2,keepdim=True)+1e-6)
        v = sample(32,3)
        beta = sample(3).sigmoid()
        decay = (-sample(1).squeeze(-1).exp()*torch.nn.functional.softplus(sample(1).squeeze(-1))).exp()
        diag = torch.diag_embed(beta)
        check = (torch.eye(3,dtype=dtype)+diag@torch.tril(k.mT@k,-1))@triangle(k,beta)
        require((check-diag).abs().max() < tol,'triangular solve')
        ref = sequential(ref,k,v,beta,decay)
        got = wy(got,k,v,beta,decay)
        q = torch.nn.functional.normalize(sample(1,64),dim=-1)/8
        err = max((ref-got).abs().max().item(),(q@ref-q@got).abs().max().item())
        require(math.isfinite(err) and err <= tol,'GDP prefix')
        worst = max(worst,err)
    return worst


def check_gate():
    logits = torch.log(torch.tensor([1.,2.,5.],dtype=torch.float64))
    v = torch.tensor([2.,3.,-1.],dtype=torch.float64)
    t,m = fisher(logits,v)
    require(abs(t.item()-(27/8-(3/8)**2)) < 1e-14,'Fisher')
    require(abs(m.item()-math.log(2.5)) < 1e-14,'margin')
    require(exit_two(t,m,2.,.9) and not exit_two(t,m,1.,.9)
            and not exit_two(t,m,2.,1.) and not exit_two(1.,1.,1.,1.),'gate')
    require(abs(fisher(logits+10,v+42)[0]-t) < 1e-13,'gauge')
    require(halfshift_pointer([1,2,3,1,2],4)==[3,1,2,3],'induction')
    for i in range(5):
        oracle = iter(range(5))
        seq,n = verify_prefix(list(range(i))+[12]*(4-i),oracle.__next__,5)
        require(n==i and seq==list(range(i+1)),'greedy rejection')


def check_a3():
    out = {}
    weight = torch.randn(128,256)
    require((fwht8(fwht8(weight))-weight).abs().max()<1e-6,'FWHT')
    data,cosets,scale = pack(weight)
    require((((data&15)+(data>>4)).reshape(-1,4).sum(1)%2==0).all(),'D8 parity')
    w = unpack(data,cosets,scale)
    require((weight-w).norm()/weight.norm()<.15,'pack')
    for n in (16,256,1024):
        x = torch.randn(2,n,256).relu().square()
        x[0,0].zero_()
        logits = a3(x)@w.T
        for cut in (1,n//2,n-1):
            alt = x.clone()
            alt[0,cut:]+=1000
            alt[1]*=777
            y = a3(alt)@w.T
            require(torch.isfinite(y).all() and not torch.equal(y[0,cut:],logits[0,cut:]),'active')
            require(torch.equal(y[0,:cut].view(torch.int32),logits[0,:cut].view(torch.int32)),'prefix')
        alt = x.clone()
        alt[1]*=777
        require(torch.equal((a3(alt)@w.T)[0],logits[0]),'companion')
        def bad(a):
            step = a.amax()/32767
            return (a/step).round()*step@w.T
        require(not torch.equal(bad(x)[0],bad(alt)[0]),'planted global leak')
        out[n]=0
    return out


if __name__ == '__main__':
    torch.set_num_threads(1)
    torch.random.default_generator.manual_seed(353)
    check_gate()
    result = dict(fp64=check_wy(torch.float64,1e-11),fp32=check_wy(torch.float32,1e-5),
                  a3_changes=check_a3(), C1_C2='PASS',pointer='PASS',prefixes=64)
    print(json.dumps(result,sort_keys=True))

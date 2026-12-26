"""Offline Track A. Frozen BF16 trunk, FP32 coupling fit and Schur pivots."""
import gc
import json
import math
import os
from pathlib import Path
import random
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inventory import MODEL, WEIGHTS, TOKENIZER, REV, check, digest, save
import torch
import torch.nn.functional as F
from safetensors.torch import load_file, save_file

clock = time.perf_counter
D = 'cuda'
BF = torch.bfloat16
MASK = 151643
ARMS = ['schur','pact','shuffle','confidence','ten','cache','refresh','clean','clean_shuffle']
SWAPS = {78:576,157:577,213:578}


def safe():
    while os.path.exists('PAUSE'):
        time.sleep(.01)


def finite(*xs):
    check(bool(torch.stack([torch.isfinite(x).all() for x in xs]).all()),'invalid tensor')


def norm(x,w):
    z = x.float()
    return w*(z*torch.rsqrt(z.square().mean(-1,keepdim=True)+1e-6)).to(BF)


def rows(x,i):
    return x.gather(1,i[...,None].expand(-1,-1,x.size(-1)))


def put(x,i,y):
    x.scatter_(1,i[...,None].expand_as(y),y)


class Trunk:
    def __init__(self):
        check(digest(MODEL/'model.safetensors') == WEIGHTS,'weight pin')
        w = load_file(str(MODEL/'model.safetensors'),device='cuda:0')
        self.e = w.pop('model.embed_tokens.weight')
        check(self.e.dtype == BF and torch.equal(w.pop('lm_head.weight'),self.e),'tied BF16')
        self.final = w.pop('model.norm.weight')
        self.layers = []
        for l in range(24):
            def take(s):
                return w.pop(f'model.layers.{l}.'+s)
            def join(keys,suffix):
                return torch.cat([take('self_attn.'+k+'_proj.'+suffix) for k in keys])
            self.layers.append((take('input_layernorm.weight'),join('qkv','weight'),join('qkv','bias'),
                take('self_attn.o_proj.weight'),take('post_attention_layernorm.weight'),
                torch.cat([take('mlp.'+s+'_proj.weight') for s in ('gate','up')]),take('mlp.down_proj.weight')))
        check(not w,'unused weights')
        angle = torch.outer(torch.arange(193).float(),1./(1e6**(torch.arange(0,64,2).float()/64))).repeat(1,2)
        self.c,self.s = [z.to(D,BF)[None,:,None,:] for z in (angle.cos(),angle.sin())]
        self.basis = {}

    def rotate(self, y):
        y = y.unflatten(-1,(-1,64))
        a,b = y.chunk(2,-1)
        return (y*self.c+torch.cat((-b,a),-1)*self.s).transpose(1,2)

    def approx(self,l,a,old,changed,mode='both'):
        # Cache pre-RoPE K, V and compressed coefficients only. Never project
        # all current K,V in the combined refresh branch.
        _,w,b,*_ = self.layers[l]
        proj,basis = self.basis[l]
        prev_k,prev_v,prev_coef = old
        q = F.linear(a,w[:896],b[:896])
        coef = F.linear(a,proj)
        v = prev_v + F.linear(coef-prev_coef,basis)
        k = prev_k.clone()
        ck,cv = F.linear(rows(a,changed),w[896:],b[896:]).chunk(2,-1)
        put(k,changed,ck)
        put(v,changed,cv)
        if mode == 'freeze_only':
            v = F.linear(a,w[1024:],b[1024:])
        if mode == 'rank_only':
            k = F.linear(a,w[896:1024],b[896:1024])
        return q,k,v,coef

    def forward(self,ids,sites,changed=None,cache=None,refresh=(),record=None,mode='both'):
        x = self.e[ids]
        for l,(ln,w,b,o,post,gu,down) in enumerate(self.layers):
            if l == 0 and cache is not None and l in cache:
                qkv = cache[l]
                put(qkv,changed,self.lookup[ids.gather(1,changed)])
                q,k,v = qkv.split((896,128,128),-1)
            else:
                a = norm(x,ln)
                if l in refresh and l in cache:
                    q,k,v,coef = self.approx(l,a,cache[l],changed,mode)
                    cache[l] = (k,v,coef)
                else:
                    qkv = F.linear(a,w,b)
                    q,k,v = qkv.split((896,128,128),-1)
                    if l == 0 and cache is not None:
                        cache[0] = qkv
                    if l in refresh:
                        cache[l] = (k.contiguous(),v.contiguous(),F.linear(a,self.basis[l][0]))
            if record is not None:
                record.append((q,k,v))
            y = F.scaled_dot_product_attention(self.rotate(q),self.rotate(k).repeat_interleave(7,1),
                v.unflatten(-1,(2,64)).transpose(1,2).repeat_interleave(7,1),is_causal=False)
            x = x + F.linear(y.transpose(1,2).reshape(4,193,896),o)
            g,u = F.linear(norm(x,post),gu).chunk(2,-1)
            x = x + F.linear(F.silu(g)*u,down)
        h = norm(rows(x,127+sites),self.final)
        return h,F.linear(h,self.e)


def greedy(logits):
    z = logits.float()
    best,ids = z.max(-1)
    return ids,best-z.logsumexp(-1)


def canvas(prefix):
    return torch.cat((prefix,prefix.new_full((4,65),MASK)),1)


def opens():
    return torch.arange(65,device=D).expand(4,-1)


def features(h,w):
    return F.normalize(F.linear(h.float(),w),dim=-1)


def gram(u):
    return u@u.transpose(1,2)


def schur(logp,c,n,trace=None):
    active = logp.clone()
    selected = []
    for _ in range(n):
        diag = c.diagonal(dim1=1,dim2=2)
        k = (active + .5*(.1+diag).log()).argmax(1,keepdim=True)
        if trace is not None:
            trace.append(diag.clone())
        selected.append(k)
        col = rows(c,k)
        denom = .1+diag.gather(1,k)
        c = c - col.transpose(1,2)*col/denom.unsqueeze(2)
        active.scatter_(1,k,-torch.inf)
    return torch.cat(selected,1)


def pact_sites(logp,sites,n):
    # Maximum feasible gap never increases after a pick. This is the
    # quota version of the stable gap=8..1 loop in run_open_dcoder.py.
    gap = torch.full_like(sites,8)
    chosen = []
    for _ in range(n):
        eligible = gap == gap.amax(1,keepdim=True)
        k = logp.masked_fill(~eligible,-torch.inf).argmax(1,keepdim=True)
        chosen.append(k)
        gap = torch.minimum(gap,(sites-sites.gather(1,k)).abs())
    return torch.cat(chosen,1)


def event():
    return torch.cuda.Event(enable_timing=True)


@torch.no_grad()
def generate(net,prefix,arm,heads,seed,audit=None):
    total = 10 if arm=='ten' else 8
    cache = {} if arm in ('cache','refresh') else None
    refresh = range(1,24) if arm=='refresh' else ()
    rng = torch.Generator(device=D).manual_seed(seed)
    marks = [(event(),event()) for _ in range(total)]
    torch.cuda.synchronize()
    t0 = time.perf_counter_ns()
    x,sites,changed = canvas(prefix),opens(),None
    trajectory,valid = [],[]
    for r,(beg,end) in zip(range(total,0,-1),marks):
        safe()
        m = sites.size(1)
        n = (m+r-1)//r
        h,z = net.forward(x,sites,changed,cache,refresh)
        if audit is not None:
            rec = []
            refh,ref = net.forward(x,sites,record=rec)
            residual = (torch.cat(rec[0],-1)-cache[0]).abs().max()
            audit.append([float(residual),float((h-refh).abs().max()),float((z-ref).abs().max())])
            del rec,refh,ref
        pred,lp = greedy(z)
        valid.append(torch.isfinite(lp).all())
        beg.record()
        if arm == 'pact':
            idx = pact_sites(lp,sites,n)
        elif arm in ('confidence','ten'):
            idx = lp.argsort(dim=1,descending=True,stable=True)[:,:n]
        else:
            u = features(h,heads[arm.startswith('clean')])
            if arm in ('shuffle','clean_shuffle'):
                u = rows(u,torch.rand((4,m),generator=rng,device=D).argsort(1))
            idx = schur(lp,gram(u),n)
        pick = sites.gather(1,idx)
        changed = pick+128
        x.scatter_(1,changed,pred.gather(1,idx))
        sites = sites.scatter(1,idx,65).sort(1).values[:,:m-n]
        trajectory.append(pick)
        end.record()
    torch.cuda.synchronize()
    ns = time.perf_counter_ns()-t0
    check(bool(torch.stack(valid).all()),'invalid generation')
    selector = sum(a.elapsed_time(b) for a,b in marks)
    path = torch.cat(trajectory,1)
    check(torch.equal(path.sort(1).values,opens()),'commit permutation')
    return dict(ns=ns,selector_ms=selector,pred=x[:,128:].tolist(),picks=path.tolist())



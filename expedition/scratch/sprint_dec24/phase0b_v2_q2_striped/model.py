"""Qwen2.5-1.5B reference path extracted from local V3–V5."""
from kernels_v5 import route
import hashlib
import math
from pathlib import Path
import random
from time import perf_counter_ns as now

import torch
import torch.nn.functional as F
from safetensors import safe_open

HUB = Path.home()/".cache/huggingface/hub"
MODEL = HUB/"models--Qwen--Qwen2.5-1.5B/snapshots/8faed761d45a263340a0528343f099c05c9a4323"
WIKI = HUB/"datasets--Salesforce--wikitext/snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1"
NAMES = ["self_attn."+c+"_proj" for c in "qkvo"]+["mlp."+c+"_proj" for c in ("gate","up","down")]
SEQ = 256
N = 1024
LAYERS = 28


def digest(t):
    return hashlib.sha256(t.cpu().contiguous().numpy().tobytes()).hexdigest()


def weight(f,name,device):
    return f.get_tensor("model."+name+".weight").to(device=device,dtype=torch.float16)


def norm(x,w):
    a = x.float()
    return (a*torch.rsqrt(a.square().mean(-1,keepdim=True)+1e-6)).half()*w


def rotary(device):
    ang = torch.arange(SEQ,device=device).float()[:,None] * (1./(1e6**(torch.arange(0,128,2,device=device).float()/128)))
    a = ang.repeat(1,2)
    return a.cos().half(),a.sin().half()


def block(x,aux,rope,linear):
    ln1,ln2,bias = aux
    c,s = rope
    a = norm(x,ln1)
    def att(i):
        y = (linear(i,a)+bias[i]).view(-1,SEQ,12 if i==0 else 2,128).transpose(1,2)
        if i!=2:
            y = y*c + torch.cat((-y[...,64:],y[...,:64]),-1)*s
        return y if i==0 else y.repeat_interleave(6,dim=1)
    v = F.scaled_dot_product_attention(att(0),att(1),att(2),is_causal=True)
    x = x+linear(3,v.transpose(1,2).reshape(-1,1536))
    a = norm(x,ln2)
    return x+linear(6,F.silu(linear(4,a))*linear(5,a))


def move(tree,device):
    if isinstance(tree,torch.Tensor):
        return tree.to(device)
    return type(tree)(move(item,device) for item in tree)


CLIP = (1.,.975,.95,.925,.9,.875,.85,.825,.8)
def hadamard(device):
    h = torch.ones(1,1,device=device)
    for _ in range(7):
        h = torch.cat([torch.cat([h,h],1),torch.cat([h,-h],1)])
    return h/math.sqrt(128)


def unpack(op):
    p,s = op
    q = torch.stack([p&15,p>>4],-1).flatten(1).T.contiguous()
    return (q.half()-7)*s.T.repeat_interleave(128,1)


def w4(w,x):
    a = w.float().view(len(w),-1,128)
    h = x.float().square().mean(0).view(1,-1,128)
    mx = a.abs().amax(-1).clamp_min(1e-7)/7
    best = torch.full_like(mx,torch.inf)
    scale = torch.zeros_like(mx)
    for c in CLIP:
        s = (mx*c).half().float().clamp_min(2**-24)
        err = ((a/s[...,None]).round().clamp_(-7,7)*s[...,None]-a).square()
        loss = (h*err).sum(-1)
        scale = torch.where(loss<best,s,scale)
        best = torch.minimum(best,loss)
    q = ((a/scale[...,None]).round().clamp_(-7,7)+7).byte().view_as(w).T.contiguous()
    p = q[:,0::2] | (q[:,1::2]<<4)
    s = scale.half().T.contiguous()
    restored = torch.stack([p&15,p>>4],-1).flatten(1)
    if not torch.equal(q,restored) or not torch.equal(unpack((p,s)),((q.T.half()-7).view_as(a)*scale.half()[...,None]).view_as(w)):
        raise RuntimeError("W4 pack")
    return (p,s),dict(codes=q[0,:32].tolist(),bytes=p[0,:16].tolist(),roundtrip=q.numel(),
                      packed=digest(p),scale=digest(s),scales=s.numel())


def auxiliary(f,l):
    pre = f"layers.{l}."
    aux = [weight(f,pre+k+"_layernorm","cuda") for k in ("input","post_attention")]
    aux.append([f.get_tensor("model."+pre+k+".bias").to("cuda",torch.float16) for k in NAMES[:3]])
    return aux


GROUPS = ((0,1,2),(3,),(4,5),(6,))
def inverse_factor(x,H):
    z = (x.float().reshape(-1,128)@H).view_as(x)
    gram = z.T@z/len(x)
    damp = .01*gram.diagonal().mean()
    gram.diagonal().add_(damp)
    # Cholesky in reverse order gives G=U U^T. Then R=inv(U), G^-1=R^T R.
    rev = gram.flip((0,1))
    del gram,z
    L = torch.linalg.cholesky(rev)
    del rev
    U = L.flip((0,1))
    del L
    R = torch.eye(len(U),device=x.device,dtype=torch.float32)
    torch.linalg.solve_triangular(U,R,upper=True,out=R)
    return R.contiguous(),float(damp)


def dense_weights(layer):
    return [torch.cat([unpack(layer[j]) for j in g]) for g in GROUPS]


def attend(x,aux,rope,project,activate):
    qkv = project(0,norm(x,aux[0])).split((1536,256,256),1)
    c,s = rope
    def head(i):
        v = (qkv[i]+aux[2][i]).view(-1,256,12 if not i else 2,128).transpose(1,2)
        if i!=2:
            v = v*c+torch.cat((-v[...,64:],v[...,:64]),-1)*s
        return v if i==0 else v.repeat_interleave(6,dim=1)
    a = F.scaled_dot_product_attention(head(0),head(1),head(2),is_causal=True)
    x = x+project(1,a.transpose(1,2).reshape(-1,1536))
    gu = project(2,norm(x,aux[1]))
    return x+project(3,activate(gu))



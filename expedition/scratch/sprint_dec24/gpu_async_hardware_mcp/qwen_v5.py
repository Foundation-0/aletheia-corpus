"""Train-only W4 thresholds and full inverse-Hessian GPTQ, followed by causal evaluation."""
import math
import time
import torch
from torch.nn import functional as F
from qwen_v4 import (N, NAMES, MODEL, split_data, weight, norm, rotary, block, move, auxiliary,
                     hadamard, unpack, w4, CLIP, digest, gold, unpack2, decode2, logprob, measure, optimal)
from kernels_v5 import _feedback, _shuffle, route

PROTECTED = (0,26,27)
GROUPS = ((0,1,2),(3,),(4,5),(6,))
BATCH = (1,2,8,32)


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


def gptq(w,H,R,damp):
    n,k = w.shape
    a = (w.float().reshape(-1,128)@H).view(n,k)
    q = torch.empty_like(a,dtype=torch.uint8)
    err = a.new_empty((n,128))
    scales = []
    for j in range(0,k,128):
        mag = a[:,j:j+128].abs()
        s = 1.5*mag.mean(1)
        for _ in range(6):
            keep = mag>.5*s[:,None]
            s = (mag*keep).sum(1)/keep.sum(1).clamp_min(1)
        s = s.clamp_min(2**-24).half()
        scales.append(s)
        _feedback[(n,)](a[:,j:],R[j:,j:],s,q[:,j:],err,k,num_warps=1,num_stages=2)
        if j+128<k:
            a[:,j+128:].addmm_(err,R[j:j+128,j+128:],alpha=-1.)
    q = q.view(n,-1,4)
    p = q[:,:,0] | (q[:,:,1]<<2) | (q[:,:,2]<<4) | (q[:,:,3]<<6)
    if not torch.equal(q,unpack2(p)) or int(q.max())>2:
        raise RuntimeError("ternary round trip")
    scale = torch.stack(scales,1).unsqueeze(-1)
    return (p,scale),dict(roundtrip=q.numel(),packed=digest(p),scale=digest(scale),
                          damp=damp,panels=k//128,feedback=float(err.square().sum()))


def threshold(a):
    # Exact order statistics via monotone positive half bit patterns, including ties.
    hist = torch.bincount(a.abs().view(torch.int16).flatten().int(),minlength=32768)
    cdf = hist.cumsum(0)
    out = {}
    for p in (35,25):
        index = (a.numel()-1)*(100-p)//100
        i = int(torch.searchsorted(cdf,index+1))
        value = torch.tensor(i,dtype=torch.int16).view(torch.float16).item()
        out[str(p)] = dict(tau=value,index=index,below=int(cdf[i-1]) if i else 0,at=int(hist[i]))
    return out


def calibrate(f,mon,d,emb,train):
    x = emb[train[:-1]]
    H = hadamard(x.device)
    ops,twos,auxs = [],[],[]
    d.update(calibration=dict(split="train",inputs=len(x),clip=CLIP,protected=PROTECTED,damp=.01),
             matrices=[],thresholds=[],gptq_s=0.)
    for l in range(28):
        layer,t = [],[]
        auxs.append(auxiliary(f,l))
        R,damp = None,None
        def project(i,a):
            nonlocal R,damp
            mon.wait_safe()
            w = weight(f,f"layers.{l}."+NAMES[i],"cuda")
            op,meta = w4(w,a)
            layer.append(move(op,"cpu"))
            if i==6:
                d["thresholds"].append(threshold(a))
            torch.cuda.synchronize()
            tic = time.monotonic()
            if i in (0,3,4,6):
                R = None
                R,damp = inverse_factor(a,H)
            op2,meta2 = gptq(w,H,R,damp)
            t.append(move(op2,"cpu"))
            d["gptq_s"] += time.monotonic()-tic
            d["matrices"].append(dict(l=l,name=NAMES[i],shape=list(w.shape),w4=meta,w2=meta2))
            return F.linear(a,w)
        x = block(x,auxs[-1],rotary(x.device),project)
        R = None
        ops.append(layer)
        twos.append(t)
        torch.cuda.empty_cache()
        if l%4==3:
            print("fit",l+1,"GPTQ s",round(d["gptq_s"],2),flush=True)
    return ops,twos,auxs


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


def get_tau(d,p,l):
    return None if p==100 else torch.tensor([d["thresholds"][l][str(p)]["tau"]],device="cuda")


def test_arms(mon,d,ops,twos,auxs,emb,ln,test,dp):
    rope = rotary("cuda")
    H = hadamard("cuda")
    full = None
    masks = {35:[],25:[]}
    for arm,p in (("ternary",100),("protected",100),("w4",100),("w4",35),("w4",25)):
        x = emb[test[:-1]]
        for l in range(28):
            mon.wait_safe()
            if arm=="w4" or (arm=="protected" and l in PROTECTED):
                ws = dense_weights(move(ops[l],"cuda"))
            else:
                ws = [torch.cat([decode2(move(twos[l][j],"cuda"),H) for j in g]) for g in GROUPS]
            tau = get_tau(d,p,l)
            def act(gu):
                h = route(gu,tau,False)[0]
                if tau is not None:
                    mask = h!=0
                    masks[p].append(mask.cpu())
                    for b in BATCH:
                        counts = mask.view(-1,b,8960).any(1).sum(1).tolist()
                        d["unions"].append(dict(p=p,l=l,b=b,counts=counts))
                return h
            x = attend(x,auxs[l],rope,lambda i,a:F.linear(a,ws[i]),act)
            del ws
        z = F.linear(norm(x,ln),emb)
        if arm=="w4" and p==100:
            full = logprob(z).cpu()
        measure(mon,d,arm,p,0,z,test[1:,None],dp,full)
        d["quality"][-1].pop("k")
        del z
        torch.cuda.empty_cache()
    return masks


def quality(mon,d,f):
    emb = weight(f,"embed_tokens","cuda")
    ln = weight(f,"norm","cuda")
    train,test = (torch.tensor(d["corpus"][s]["tokens"],device="cuda") for s in ("train","test"))
    ops,twos,auxs = calibrate(f,mon,d,emb,train)
    torch.cuda.empty_cache()
    ref,samples = gold(f,mon,emb,ln,test,auxs)
    d.update(quality=[],unions=[])
    z = F.linear(ref,emb)
    dp = logprob(z)
    measure(mon,d,"dense",100,0,z,test[1:,None],dp)
    d["quality"][-1].pop("k")
    del z
    torch.cuda.empty_cache()
    masks = test_arms(mon,d,ops,twos,auxs,emb,ln,test,dp)
    return ops,move(samples,"cpu"),move(auxs,"cpu"),emb[test[:32]].cpu(),masks,dp.cpu()


def shuffled(mon,d,f,ops,auxs,masks,dp,save):
    # One random permutation per (draw,layer), shared by budgets and token positions.
    # Permuting the mask preserves every token count and every set-union count.
    start = time.monotonic()
    rope = rotary("cuda")
    ln = weight(f,"norm","cuda")
    test = torch.tensor(d["corpus"]["test"]["tokens"],device="cuda")
    initial = weight(f,"embed_tokens","cuda")[test[:-1]]
    target = test[1:,None]
    d.update(null=[],shuffle=[],null_start_ns=time.perf_counter_ns())
    for offset in range(0,600,200):
        for p in (35,25):
            states = initial.repeat(200,1)
            for l in range(28):
                mon.wait_safe()
                ws = dense_weights(move(ops[l],"cuda"))
                seed = 325500000+offset*100+l
                gen = torch.Generator(device="cuda").manual_seed(seed)
                perms = torch.rand((200,8960),dtype=torch.float64,device="cuda",generator=gen).argsort(1).int()
                mask = masks[p][l].cuda()
                d["shuffle"].append(dict(p=p,l=l,offset=offset,seed=seed,sha=digest(perms),
                                         kept=int(mask.sum()),tokens=digest(mask.sum(1))))
                for j in range(0,200,8):
                    sl = slice(j*N,(j+8)*N)
                    def act(gu):
                        h = gu.new_empty((len(gu),8960))
                        _shuffle[(h.numel()//512,)](gu,mask,perms[j:],h,N)
                        return h
                    states[sl] = attend(states[sl],auxs[l],rope,lambda i,a:F.linear(a,ws[i]),act)
                    if j%40==32:
                        torch.cuda.synchronize()
                        mon.wait_safe()
                del ws
                if l%7==6:
                    print("null",offset,p,l+1,round(time.monotonic()-start,2),flush=True)
            torch.cuda.empty_cache()
            emb = weight(f,"embed_tokens","cuda")
            ref = dp.cuda()
            for j,x in enumerate(states.split(N)):
                mon.wait_safe()
                z = F.linear(norm(x,ln),emb)
                path = optimal(z,target)
                chunks = []
                for v,r in zip(z.split(128),ref.split(128)):
                    lp = v.float().log_softmax(1)
                    chunks.append(((r-lp)*r.exp()).sum(1).double().mean())
                kl = torch.stack(chunks).view(4,2).mean(1).tolist()
                d["null"].append(dict(p=p,draw=offset+j+1,nll=path[0][1:5],kl=kl,opt=path))
                del z,lp
            del states,ref,emb,r,x,v
            torch.cuda.empty_cache()
            d["null_seconds"] = time.monotonic()-start
            print("draws",len(d["null"]),d["null_seconds"],flush=True)
            save()

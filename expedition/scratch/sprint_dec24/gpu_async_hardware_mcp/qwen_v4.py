"""Fixed train-weighted symmetric RTN and diagonal-Hessian Hadamard ternary PTQ."""
import json
import math
from pathlib import Path
import torch
from torch.nn import functional as F
from safetensors import safe_open
from qwen_v3 import MODEL,NAMES,N,SEQ,LAYERS,corpus,weight,norm,rotary,block,digest,move
from kernels_v4 import moments

ROOT = Path(__file__).resolve().parent
CLIP = (1.,.975,.95,.925,.9,.875,.85,.825,.8)
PCTS = (15,20,25,35,50,70,100)


def split_data():
    c = corpus()
    prev = json.loads((ROOT/"replay_v3.json").read_bytes())["corpus"]
    if any(v != prev[k] for k,v in c.items()):
        raise RuntimeError("V3 split changed")
    return c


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


def ternary(w,x,H):
    # Block diagonal orthonormal rotation. Fit scale in rotated Hessian diagonal metric.
    a = (w.float().view(-1,128)@H).view(len(w),-1,128)
    diag = (x.float().view(-1,128)@H).view(len(x),-1,128).square().mean(0)
    diag = diag + .01*diag.mean(-1,keepdim=True)
    mag = a.abs()
    s = 1.5*mag.mean(-1,keepdim=True)
    for _ in range(6):
        mass = (mag>.5*s)*diag
        s = (mass*mag).sum(-1,keepdim=True)/mass.sum(-1,keepdim=True).clamp_min(1e-20)
    q = (a.sign()*(mag>.5*s)+1).byte().view(len(w),-1,4)
    p = q[:,:,0] | (q[:,:,1]<<2) | (q[:,:,2]<<4) | (q[:,:,3]<<6)
    if not torch.equal(q,unpack2(p)):
        raise RuntimeError("W2 pack")
    return (p,s.half()),dict(packed=digest(p),diag=digest(diag),roundtrip=q.numel())


def unpack2(p):
    return torch.stack([(p>>i)&3 for i in (0,2,4,6)],-1)


def decode2(op,H):
    p,s = op
    # Fold H back into FP16 effective weights for perplexity evaluation only.
    a = (unpack2(p).float().view(len(p),-1,128)-1)*s
    return (a.view(-1,128)@H).half().view(len(p),-1)


def auxiliary(f,l):
    pre = f"layers.{l}."
    aux = [weight(f,pre+k+"_layernorm","cuda") for k in ("input","post_attention")]
    aux.append([f.get_tensor("model."+pre+k+".bias").to("cuda",torch.float16) for k in NAMES[:3]])
    return aux


def fit(f,mon,d,emb,train):
    x = emb[train[:-1]]
    H = hadamard(x.device)
    ops,twos,auxs = [],[],[]
    d.update(calibration=dict(split="train",inputs=len(x),clip=CLIP,ternary="had128-diag"),matrices=[])
    for l in range(LAYERS):
        layer,t = [],[]
        auxs.append(auxiliary(f,l))
        def calibrate(i,a):
            mon.wait_safe()
            w = weight(f,f"layers.{l}."+NAMES[i],"cuda")
            op,meta = w4(w,a)
            layer.append(move(op,"cpu"))
            op2,meta2 = ternary(w,a,H)
            t.append(move(op2,"cpu"))
            d["matrices"].append(dict(l=l,name=NAMES[i],shape=list(w.shape),w4=meta,w2=meta2))
            return F.linear(a,w)
        x = block(x,auxs[-1],rotary(x.device),calibrate)
        ops.append(layer)
        twos.append(t)
        if l%4==3:
            print("fit",l+1,flush=True)
    return ops,twos,auxs


def gold(f,mon,emb,ln,test,auxs):
    x = emb[test[:-1]]
    samples = []
    for l in range(LAYERS):
        taps = []
        def project(i,a):
            mon.wait_safe()
            if i in (0,3,4):
                taps.append(a[:32].clone())
            w = weight(f,f"layers.{l}."+NAMES[i],"cuda")
            return F.linear(a,w)
        x = block(x,auxs[l],rotary(x.device),project)
        samples.append(taps)
    return norm(x,ln),samples


def optimal(z,target):
    # Convex NLL in inverse temperature. Use Newton inside a sign-changing bracket.
    peak = z.amax(1).float()
    y = z.gather(1,target).flatten().float()-peak
    stats = z.new_empty((N,(z.size(1)+2047)//2048,3),dtype=torch.float32)
    beta = z.new_empty(1,dtype=torch.float32)
    path = []
    def at(b):
        beta.fill_(b)
        moments(z,peak,stats,beta)
        s,m,v = stats.double().sum(1).unbind(1)
        m = m/s
        loss = (s.log()-b*y.double()).view(4,-1).mean(1)
        row = [b]+torch.cat([loss,(m-y).mean()[None],(v/s-m*m).mean()[None]]).tolist()
        path.append(row)
        return row[-2],row[-1]
    b = 1.
    lo,hi = 0.,math.inf
    for _ in range(36):
        g,h = at(b)
        if abs(g)<2e-6 or (b==0 and g>=0):
            break
        if g>0:
            hi = b
        else:
            lo = b
        cand = b-g/max(h,1e-12)
        if cand<=lo or cand>=hi:
            cand = (lo+hi)/2 if math.isfinite(hi) else 2*b
        b = cand
    return path


def logprob(z):
    result = z.new_empty(z.shape,dtype=torch.float32)
    for i in range(0,N,64):
        result[i:i+64] = z[i:i+64].float().log_softmax(1)
    return result


def measure(mon,d,arm,p,j,z,target,dp,full=None):
    mon.wait_safe()
    nll,kl,kf = [],[],[]
    for i in range(0,N,64):
        sl = slice(i,i+64)
        lp = z[sl].float().log_softmax(1)
        nll.append(-lp.gather(1,target[sl]).double().mean())
        for ref,rows in [(dp,kl),(full,kf)]:
            if ref is not None:
                rp = ref[sl].to(z.device)
                rows.append(((rp-lp)*rp.exp()).sum(1).double().mean())
    def chunks(rows):
        return torch.stack(rows).view(4,-1).mean(1).tolist() if rows else []
    row = dict(arm=arm,p=p,draw=j,k=8960*p//100,seed=325400000+j*100 if j else None,
               nll=chunks(nll),kl=chunks(kl),kl_full=chunks(kf),opt=optimal(z,target))
    d["quality"].append(row)
    if j<=1:
        print(arm,p,j,"PPL",math.exp(sum(row["nll"])/4),"beta",row["opt"][-1][0],flush=True)


def evaluate(mon,d,ops,auxs,emb,ln,test,dp,arm):
    is4 = arm=="w4"
    H = hadamard(emb.device)
    rope = rotary(emb.device)
    full = None
    groups = [[(100,0)]]+ [[(p,0),(p,1)] for p in (PCTS[:-1] if is4 else [25,35])]
    if is4:
        groups.extend([(p,j) for j in range(start,min(start+25,101))]
                      for p in (35,25) for start in range(2,101,25))
    norms = []
    for group in groups:
        p = group[0][0]
        k = p*8960//100
        states = emb[test[:-1]].repeat(len(group),1)
        for l,layer in enumerate(ops):
            mon.wait_safe()
            ws = [unpack(op) if is4 else decode2(op,H) for op in layer]
            if len(norms)==l:
                norms.append(ws[-1].float().norm(dim=0))
            for idx,(_,j) in enumerate(group):
                sl = slice(idx*N,(idx+1)*N)
                def project(i,a):
                    if i==6 and p<100:
                        if j:
                            gen = torch.Generator(device=a.device).manual_seed(325400000+j*100+l)
                            scores = torch.rand(a.shape,device=a.device,generator=gen)
                        else:
                            scores = a.float().abs()*norms[l]
                        ids = scores.topk(k,dim=1,sorted=False).indices
                        a = torch.zeros_like(a).scatter_(1,ids,a.gather(1,ids))
                        if is4 and not j and p in (25,35):
                            for b in (1,8,32):
                                counts = (a.view(-1,b,8960)!=0).any(1).sum(1)
                                d["unions"].append(dict(b=b,p=p,l=l,counts=counts.tolist()))
                    return F.linear(a,ws[i])
                states[sl] = block(states[sl],auxs[l],rope,project)
                if idx%5==4:
                    torch.cuda.synchronize()
                    mon.wait_safe()
            del ws
        for idx,(_,j) in enumerate(group):
            z = F.linear(norm(states[idx*N:(idx+1)*N],ln),emb)
            if is4 and p==100:
                full = logprob(z).cpu()
            # KL to Full is only needed for the two active policies.
            measure(mon,d,arm,p,j,z,test[1:,None],dp,full if not j else None)
            del z
        del states
        torch.cuda.empty_cache()
        print("quality",len(d["quality"]),round(torch.cuda.max_memory_allocated()/2**20),flush=True)
    return norms


def quality(mon,d,f):
    emb = weight(f,"embed_tokens","cuda")
    ln = weight(f,"norm","cuda")
    train,test = (torch.tensor(d["corpus"][s]["tokens"],device="cuda") for s in ("train","test"))
    ops,twos,auxs = fit(f,mon,d,emb,train)
    torch.cuda.empty_cache()
    ref,samples = gold(f,mon,emb,ln,test,auxs)
    d["quality"] = []
    d["unions"] = []
    z = F.linear(ref,emb)
    dp = logprob(z)
    measure(mon,d,"dense",100,0,z,test[1:,None],dp)
    del z
    torch.cuda.empty_cache()
    evaluate(mon,d,move(twos,"cuda"),auxs,emb,ln,test,dp,"w2")
    torch.cuda.empty_cache()
    norms = evaluate(mon,d,move(ops,"cuda"),auxs,emb,ln,test,dp,"w4")
    return ops,move(samples,"cpu"),move(norms,"cpu"),move(auxs,"cpu"),emb[test[:32]].cpu()

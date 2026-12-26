"""Offline Qwen2.5-1.5B. Batched policy evaluation uses the decoded packed operator."""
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


def corpus():
    import pyarrow.parquet as pq
    from tokenizers import Tokenizer
    tok = Tokenizer.from_file(str(MODEL/"tokenizer.json"))
    meta = dict(model=MODEL.name, weight=(MODEL/"model.safetensors").resolve().name, wiki=WIKI.parent.name)
    for split,size in [("train",2048),("test",N)]:
        path = next(WIKI.glob(split+"-*.parquet"))
        text = "\n\n".join(pq.read_table(path,columns=["text"])["text"][:512].to_pylist())
        ids = tok.encode(text,add_special_tokens=False).ids[:size+1]
        if len(ids)!=size+1:
            raise RuntimeError("short split")
        meta[split] = dict(split=split,blob=path.resolve().name,tokens=ids)
    return meta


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


def decode(p):
    return torch.cat([(p>>shift)&3 for shift in (0,2,4,6)],1).flatten(0,1).half().sub_(1)


def calibrate(x,w):
    # Sort input columns by diagonal second moment. One optimized scalar per matrix.
    rms,perm = x.float().square().mean(0).sqrt().clamp_min(1e-6).sort(descending=True)
    a = w.T.index_select(0,perm).float()
    d,n = a.shape
    mag = a.abs()
    gamma = mag.mean()*1.5
    for _ in range(5):
        keep = mag > .5*gamma
        gamma = (mag*keep).sum()/keep.sum()
    q = a.sign()*keep
    del mag,keep
    # Train-weighted mean squared column norm of the ternary bulk in each strip.
    mass = rms.square().view(64,-1)
    g = gamma*((q.square().sum(1).view(64,-1)*mass).sum(1)/mass.sum(1)).sqrt()
    planes = (q+1).byte().view(64,4,d//256,n)
    p = planes[:,0].clone()
    for j in range(1,4):
        p |= planes[:,j] << (2*j)
    if not torch.equal(decode(p),q):
        raise RuntimeError("ternary round trip")
    # Randomized SVD of diag(rms) (W.T - gamma Q), 8 oversamples, two power iterations.
    a.sub_(q*gamma).mul_(rms[:,None])
    del q,planes
    z = a @ torch.randn((n,24),device=a.device)
    for _ in range(2):
        z = a @ (a.T @ torch.linalg.qr(z,mode="reduced").Q)
    basis = torch.linalg.qr(z,mode="reduced").Q
    small = basis.T @ a
    # Small left singular system on CPU avoids device solver workspace.
    left = torch.linalg.eigh((small@small.T).cpu().double()).eigenvectors.flip(1)[:,:16].float().to(x.device)
    u = (basis@left)/rms[:,None]
    v = left.T@small
    balance = (v.abs().amax(1)/u.abs().amax(0)).sqrt()
    return p,perm,g,gamma,(u*balance).T.half().contiguous(),(v/balance[:,None]).half().contiguous()


def fit(f,mon,meta,device,train,test,depth=LAYERS):
    emb = weight(f,"embed_tokens",device)
    ln = weight(f,"norm",device)
    x = emb[torch.cat((train[:-1],test[:-1]))]
    auxs,ops,examples = [],[],[]
    meta["layers"] = []
    rope = rotary(device)
    for l in range(depth):
        mon.wait_safe()
        prefix = f"layers.{l}."
        aux = [weight(f,prefix+k+"_layernorm",device) for k in ("input","post_attention")]
        aux.append([f.get_tensor("model."+prefix+k+".bias").to(device,torch.float16) for k in NAMES[:3]])
        auxs.append(aux)
        layer,cal,samples = [],[],[]
        def dense(i,a):
            mon.wait_safe()
            w = weight(f,prefix+NAMES[i],device)
            op = calibrate(a[:len(train)-1],w)
            layer.append(op)
            samples.append(a[-N:-N+32].clone())
            cal.append(dict(name=NAMES[i],shape=list(w.shape),gamma=float(op[3]),
                            packed_sha=digest(op[0]),perm_sha=digest(op[1]),g=op[2].tolist()))
            return F.linear(a,w)
        x = block(x,aux,rope,dense)
        ops.append(layer)
        examples.append(samples)
        meta["layers"].append(cal)
        if l%4==3:
            print("calibrated",l+1,flush=True)
    return (emb,ln,auxs,ops,examples),norm(x[-N:],ln)


def masked(x,op,k,rank,random_scores=None):
    w,perm,g,gamma,u,v = op
    t = x.index_select(1,perm)
    strips = t.view(len(x),64,-1)
    scores = strips.float().norm(dim=2)*g if random_scores is None else random_scores
    ids = scores.argsort(dim=1,descending=True)
    use = torch.arange(64,device=x.device)[None,:] < k
    mask = torch.empty_like(use).scatter_(1,ids,use)
    a = (strips*mask[:,:,None]).flatten(1)
    # Exact ternary entries. FP32 accumulation and scaling before the final cast.
    bulk = torch.mm(a,w,out_dtype=torch.float32) if x.is_cuda else a.float() @ w.float()
    h = t.float() @ u[:rank].T.float()
    return (bulk*gamma + h@v[:rank].float()).half()


def policies():
    for rank,counts in [(8,list(range(1,65))),(4,[10]),(16,[14])]:
        yield rank,False,[(k,0) for k in counts]
        yield rank,True,[(k,1) for k in counts]
        if rank in (8,4):
            yield rank,True,[(14 if rank==8 else 10,j) for j in range(2,101)]


def evaluate(mon,data,model,ref,test):
    emb,ln,auxs,ops,_ = model
    device = emb.device
    rope = rotary(device)
    target = test[1:,None]
    chunk = 128
    def logp(a):
        return F.linear(a,emb).float().log_softmax(1)
    dense = torch.cat([logp(a) for a in ref.split(chunk)])
    data["dense_nll"] = (
        -dense.gather(1,target).view(-1,SEQ).mean(1)).tolist()
    data["quality"] = []
    print("dense PPL",math.exp(sum(data["dense_nll"])/len(data["dense_nll"])),flush=True)
    for rank,null,group in policies():
        # Amortize the packed decode across multiple independent policy states.
        states = emb[test[:-1]].repeat(len(group),1)
        budgets = torch.tensor([k for k,j in group],device=device).repeat_interleave(N)[:,None]
        for l,layer in enumerate(ops):
            dec = [(decode(p),*rest) for p,*rest in layer]
            for start in range(0,len(group),4):
                mon.wait_safe()
                sl = slice(start*N,(start+4)*N)
                def project(i,a):
                    scores = None
                    if null:
                        # Same draw ID gives the same random ordering across budgets.
                        gen = torch.Generator(device=device)
                        scores = torch.cat([torch.rand((N,64),device=device,
                            generator=gen.manual_seed(325000000+j*1000+7*l+i))
                            for _,j in group[start:start+4]])
                    return masked(a,dec[i],budgets[sl],rank,scores)
                states[sl] = block(states[sl],auxs[l],rope,project)
                if start%16==0:
                    torch.cuda.synchronize()
            del dec
            if l%7==6:
                print("eval",rank,null,len(group),l+1,round(torch.cuda.max_memory_allocated()/2**20),flush=True)
        for i,(k,j) in enumerate(group):
            mon.wait_safe()
            a = norm(states[i*N:(i+1)*N],ln)
            nll,kl = [],[]
            for t in range(0,N,chunk):
                sl = slice(t,t+chunk)
                lp = logp(a[sl])
                dp = dense[sl]
                nll.append(-lp.gather(1,target[sl]).mean())
                kl.append(((dp-lp)*dp.exp()).sum(1).mean())
            vals = torch.stack(nll+kl).tolist()
            if not all(map(math.isfinite,vals)):
                raise RuntimeError(f"nonfinite quality {rank} {k} {j}")
            data["quality"].append(dict(k=k,r=rank,draw=j,nll=vals[:N//chunk],kl=vals[N//chunk:]))
        del states
        torch.cuda.empty_cache()
        print("quality rows",len(data["quality"]),flush=True)


def timed(mon,graph,samples):
    rows = []
    for _ in range(samples):
        mon.wait_safe()
        start = now()
        graph.replay()
        torch.cuda.synchronize()
        rows.append(now()-start)
    return rows


def capture(mon,fn):
    mon.wait_safe()
    fn()
    torch.cuda.synchronize()
    g = torch.cuda.CUDAGraph()
    g.capture_begin()
    fn()
    g.capture_end()
    g.replay()
    torch.cuda.synchronize()
    return g


def benchmark(mon,data,f,ops,examples):
    from kernels_v3 import real_linear
    from bench_v3 import warm
    # All 196 projections on their own true held-out dense inputs, linear portion only.
    flat = [(op,a) for layer,x in zip(ops,examples) for op,a in zip(layer,x)]
    shapes = sorted(set((a.size(1),op[-1].size(1)) for op,a in flat))
    data["real"] = []
    data["real_checks"] = []
    count = torch.full((1,),14,dtype=torch.int32,device="cuda")
    h = torch.empty(32*16,device="cuda")
    part = torch.empty(70*32*16,device="cuda")
    dense = []
    for l in range(LAYERS):
        mon.wait_safe()
        dense.extend(weight(f,f"layers.{l}."+n,"cuda") for n in NAMES)
    for b in (1,8,32):
        def dense_run(indices):
            for i in indices:
                F.linear(flat[i][1][:b],dense[i])
        def sparse_run(indices,rank):
            for i in indices:
                op,x = flat[i]
                real_linear(x[:b],op,count,rank,h,part)
        for shape in [None]+shapes:
            ix = [i for i,(op,x) in enumerate(flat) if shape is None or (x.size(1),op[-1].size(1))==shape]
            g = capture(mon,lambda:dense_run(ix))
            if shape is None:
                warm(mon,g,2.05)
            else:
                warm(mon,g,.04)
            row = dict(b=b,shape=shape,layers=len(ix),dense=timed(mon,g,16),runs={})
            data["real"].append(row)
            g.reset()
            for rank in ([8,4,16] if shape is None else [8]):
                count.fill_(14)
                for i in ix if shape is None else ():
                    op,x = flat[i]
                    y = real_linear(x[:b],op,count,rank,h,part)
                    ref = masked(x[:b],(decode(op[0]),*op[1:]),torch.full((b,1),14,device="cuda"),rank)
                    data["real_checks"].append([b,rank,i,float((y.float()-ref).norm()/ref.float().norm().clamp_min(1e-12))])
                    mon.wait_safe()
                sparse = capture(mon,lambda:sparse_run(ix,rank))
                warm(mon,sparse,.06)
                ks = list(range(1,65)) if shape is None and rank==8 else [10 if rank==4 else 14]
                random.Random(325+b).shuffle(ks)
                for k in ks:
                    count.fill_(k)
                    sparse.replay()
                    torch.cuda.synchronize()
                    row["runs"][f"{k}/{rank}"] = timed(mon,sparse,8 if len(ks)==1 or k in (10,14,24,32,48,64) else 3)
                sparse.reset()
            print("shape",b,shape,sum(row["dense"])/16e6,sum(row["runs"]["14/8"])/8e6,flush=True)


def move(tree,device):
    if isinstance(tree,torch.Tensor):
        return tree.to(device)
    return type(tree)(move(item,device) for item in tree)


def real(mon,data,save):
    meta = data["corpus"]
    train,test = (torch.tensor(meta[s]["tokens"],device="cuda") for s in ("train","test"))
    with safe_open(MODEL/"model.safetensors",framework="pt",device="cpu") as f:
        model,ref = fit(f,mon,meta,"cuda",train,test)
        # Compact long-lived allocations between phases.
        model = move(model,"cpu")
        torch.cuda.empty_cache()
        model = move(model,"cuda")
        evaluate(mon,data,model,ref,test)
        ops,examples = move(model[3:],"cpu")
        del model,ref
        torch.cuda.empty_cache()
        save()
        benchmark(mon,data,f,move(ops,"cuda"),move(examples,"cuda"))

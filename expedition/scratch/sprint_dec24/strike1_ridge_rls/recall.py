import sys, math
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from runtime import t,save,clean,Meter,seeds,rhos,sync
from models import Recall,F
from ops import solve,T,eye,ridge,linear,delta

def batch(b,rho):
    # A fresh random frame for each episode. The common direction varies by stream.
    basis=t.linalg.qr(t.randn(b,64,49,device='cuda')).Q.mT
    x=math.sqrt(rho)*basis[:,:1]+math.sqrt(1-rho)*basis[:,1:]
    ids=t.randint(256,(b,48),device='cuda')
    order=t.rand((b,48),device='cuda').argsort(1)
    return x,ids,x.gather(1,order[:,:,None].expand(-1,-1,64)),ids.gather(1,order)

def cosine(x):
    n=x.size(-2)
    return ((x.sum(-2).square().sum(-1)-x.square().sum((-1,-2)))/(n*(n-1))).mean()

def whitening(seed):
    # Measure prediction error, including transforms which change the Euclidean metric.
    t.manual_seed(seed)
    d=64
    x=t.randn(16,192,d,device='cuda',dtype=t.double)/8
    q=t.randn_like(x[:,:16])
    v=t.randn_like(x[:,:,:8])
    ortho=t.linalg.qr(t.randn(d,d,device='cuda',dtype=t.double)).Q
    transforms={'orthogonal':ortho,'anisotropic':ortho*t.logspace(-1,1,d,device='cuda',dtype=t.double)}
    rows=[]
    for lam in (1e-12,1e-4,.01,.1):
        def pred(k,z):
            return z@solve(T(k)@k+3*lam*eye(k),T(k)@v)
        p=pred(x,q)
        for label,a in transforms.items():
            e=pred(x@a,q@a)-p
            rows.append(dict(seed=seed,lam=lam,transform=label,max_abs=e.abs().max().item(),relative_l2=(e.norm()/p.norm()).item()))
    return rows

def accuracy(model,seed,rho):
    t.manual_seed(10000+seed)
    correct=cos=raw=0
    for _ in range(16):
        x,ids,q,y=batch(32,rho)
        with t.autocast('cuda',t.bfloat16):
            pred=model(x,ids,q)
            cos+=cosine(model.keys(x))
        raw+=cosine(x)
        correct+=(pred.argmax(-1)==y).sum()
    return dict(rho=rho,correct=int(correct),total=16*32*48,accuracy=correct.item()/(16*32*48),
                input_cosine=float(raw/16),encoded_cosine=float(cos/16))

@t.no_grad()
def transform_probe(model,seed):
    t.manual_seed(seed+9000)
    x,ids,q,y=batch(32,.8)
    with t.autocast('cuda',t.bfloat16):
        k=model.keys(x).double()
        query=model.keys(q).double()
        v=model.value(ids).unflatten(-1,(3,64)).transpose(1,2).double()
    ortho=t.linalg.qr(t.randn(64,64,device='cuda',dtype=t.float64)).Q
    def probe(a,lam):
        # 48 observations in 64 dimensions. Use dual form at read slots, with
        # two or three per-chunk penalties depending on the slot.
        ka=k@a
        qa=query@a
        g=ka@T(ka)
        out=t.cat([part@T(ka)@solve(g+j*lam*eye(g),v) for j,part in enumerate(qa.split([16,32],2),2)],2)
        with t.autocast('cuda',t.bfloat16):
            acc=(model.read(out.transpose(1,2).flatten(2).float()).argmax(-1)==y).float().mean()
        return out,acc.item()
    rows=[]
    for lam in (1e-12,1e-4,.01,.1):
        p,acc=probe(eye(k),lam)
        for name,a in [('orthogonal',ortho),('anisotropic',ortho*t.logspace(-1,1,64,device='cuda',dtype=t.double))]:
            z,trans_acc=probe(a,lam)
            rows.append(dict(lam=lam,transform=name,accuracy=acc,transformed_accuracy=trans_acc,
                max_abs=(p-z).abs().max().item(),relative_l2=((p-z).norm()/p.norm()).item()))
    return rows

def fit(meter,seed,kind,steps=500):
    clean()
    t.cuda.reset_peak_memory_stats()
    t.manual_seed(seed)
    model=Recall(kind).cuda()
    opt=t.optim.AdamW(model.parameters(),lr=.0006,fused=True)
    losses=[]
    start=meter.mark()
    for step in range(steps):
        x,ids,q,y=batch(32,.8)
        opt.zero_grad(set_to_none=True)
        with t.autocast('cuda',t.bfloat16):
            logits=model(x,ids,q)
            loss=F.cross_entropy(logits.flatten(0,1),y.flatten())
        loss.backward()
        t.nn.utils.clip_grad_norm_(model.parameters(),1.)
        opt.step()
        if step==0 or (step+1)%100==0:
            losses.append([step+1,loss.item(),(logits.argmax(-1)==y).float().mean().item()])
            if not math.isfinite(losses[-1][1]): raise ValueError(losses)
    stats=meter.summary(start)
    model.eval()
    with t.no_grad():
        acc=[accuracy(model,seed,rho) for rho in rhos]
        probe=transform_probe(model,seed) if kind=='ridge' else []
    print(seed,kind,losses,acc,stats,flush=True)
    return dict(seed=seed,kind=kind,parameters=sum(x.numel() for x in model.parameters()),steps=steps,
                train=losses,evaluation=acc,trained_invariance=probe,nvml_train=stats)

if __name__=='__main__':
    meter=Meter()
    data=dict(protocol='Continuous MQAR. 48 exact-cosine write keys per stream from random orthonormal frames. 48 query-only rows permuted. Independent uniform values from 256 classes. Shared trainable 3x64 address encoder, value network, decoder. BF16 dense and Flash, FP32 memory. AdamW 6e-4, batch 32, 500 steps at .8, paired held-out episodes. Transforms on both keys and queries in FP64. Full-rank control uses 192 writes and 16 independent queries, trained probe uses 48 repeated keys.',rows=[],whitening=[])
    for i,seed in enumerate(seeds):
        data['whitening'].extend(whitening(seed))
        kinds=['flash','linear','delta','ridge']
        for kind in kinds[i:]+kinds[:i]:
            data['rows'].append(fit(meter,seed,kind))
            save('gate2_mqar',data)
    meter.finish('gate2_mqar',data)

import sys,math,hashlib
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from runtime import t,save,clean,Meter,seeds,sync
from models import LM,F
from corpus import corpus

N=2048
B=4
def encode(docs):
    rows=[]
    # Each tile has a preceding byte, or a zero symbol at document start.
    for doc in docs:
        for i in range(0,len(doc),N):
            row=(doc[i-1:i] if i else b'\0')+doc[i:i+N]
            ids=t.frombuffer(bytearray(row),dtype=t.uint8).long()
            rows.append(F.pad(ids,(0,N+1-len(ids)),value=-100))
    data=t.stack(rows)
    return F.pad(data,(0,0,0,-len(data)%B),value=-100).cuda()

@t.no_grad()
def evaluate(model,data):
    model.eval()
    sums=t.zeros(N,dtype=t.double,device='cuda')
    counts=t.zeros_like(sums)
    for ids in data.split(B):
        with t.autocast('cuda',t.bfloat16):
            logits=model(ids[:,:-1].clamp_min(0))
            loss=F.cross_entropy(logits.transpose(1,2),ids[:,1:],reduction='none')
        sums+=loss.double().sum(0)
        counts+=(ids[:,1:]!=-100).sum(0)
    def score(s):
        return (sums[s].sum()/counts[s].sum()/math.log(2)).item()
    model.train()
    return dict(bpb=score(slice(None)),first512=score(slice(512)),after512=score(slice(512,None)),
        after1024=score(slice(1024,None)),bytes=int(counts.sum()),bytes_after512=int(counts[512:].sum()))

@t.no_grad()
def mutation(model,data):
    model.eval()
    x=data[:B,:-1].clamp_min(0)
    cuts=[1,17,31,32,33,63,64,65,127,128,129,511,512,513,1023,1024,1537,2047]
    diffs=[]
    with t.autocast('cuda',t.bfloat16):
        original=model(x)
        for i in cuts:
            u=x.clone()
            u[:,i:]=(u[:,i:]+113)%256
            changed=model(u)
            diffs.append(float((original[:,:i]-changed[:,:i]).abs().max()))
            if t.equal(original[:,i:],changed[:,i:]):raise ValueError('mutation inert')
    model.train()
    return dict(cuts=cuts,max_abs=diffs,pass_count=diffs.count(0.),cases=len(cuts))

def fit(meter,train,test,kind,seed):
    clean()
    t.cuda.reset_peak_memory_stats()
    t.manual_seed(seed)
    model=LM(kind,N,B).cuda()
    opt=t.optim.AdamW(model.parameters(),lr=.001,betas=(.9,.98),weight_decay=.05,fused=True)
    order=t.randperm(len(train),generator=t.Generator().manual_seed(seed))
    digest=hashlib.sha256(order.numpy().tobytes()).hexdigest()
    epoch=train.index_select(0,order.cuda()).view(-1,B,N+1)
    checks=mutation(model,test)
    losses=[]
    segments=[]
    budget=None
    start=meter.mark()
    for step,ids in enumerate(epoch):
        progress=step/len(epoch)
        lr=.0012*min(1,(step+1)/30)*(.2+.8*math.cos(progress*math.pi/2)**2)
        opt.param_groups[0]['lr']=lr
        opt.zero_grad(set_to_none=True)
        with t.autocast('cuda',t.bfloat16):
            logits=model(ids[:,:-1].clamp_min(0))
            loss=F.cross_entropy(logits.flatten(0,1),ids[:,1:].flatten())
        loss.backward()
        norm=t.nn.utils.clip_grad_norm_(model.parameters(),1.)
        opt.step()
        if budget is None and sync()-start[0]*1e-9>=6.:
            segments.append(meter.summary(start))
            budget=dict(steps=step+1,seconds=segments[0]['seconds'],evaluation=evaluate(model,test))
            start=meter.mark()
        if step%100==0 or step==len(epoch)-1:
            losses.append([step+1,loss.item()/math.log(2),float(norm)])
            if not math.isfinite(loss.item()+float(norm)): raise ValueError(losses)
            print(seed,kind,losses[-1],sync()-start[0]*1e-9,flush=True)
    segments.append(meter.summary(start))
    stats={k:sum(z[k] for z in segments) for k in ('seconds','energy_j','samples')}
    stats.update({k:max(z[k] for z in segments) for k in ('peak_vram_mb','peak_allocated_mib')})
    stats['nvml_avg_power_w']=stats['energy_j']/stats['seconds']
    result=evaluate(model,test)
    final=mutation(model,test)
    print(seed,kind,result,stats,'prefix',checks['pass_count'],final['pass_count'],flush=True)
    return dict(seed=seed,kind=kind,parameters=sum(x.numel() for x in model.parameters()),order_hash=digest,
        steps=len(epoch),positions=epoch.size(0)*B*N,at_six_seconds=budget,loss_history=losses,nvml_train=stats,evaluation=result,prefix=[checks,final])

if __name__=='__main__':
    docs=corpus()
    meter=Meter()
    train,test=[encode(docs[k][0]) for k in ['train','test']]
    data=dict(protocol='L2048. 1 epoch of document-bounded raw byte tiles, prior byte as context (zero at file start), ignore right padding. Same train order, steps, dense FLOPs and parameter count per seed. Mixer costs differ. Also evaluate at first completed step after six synchronized training seconds with evaluation excluded. 3 layers, 192 wide, 3 heads of 64, RoPE, 896 GELU FFN, pre-LN. BF16 autocast dense/attention, FP32 memories. AdamW peak .0012. Hybrid window/ridge/window. Prefix suffix +113 mod 256, B4, all logits bit-exact before and after fitting.',corpus={k:m for k,(_,m) in docs.items()},rows=[])
    for i,seed in enumerate(seeds):
        kinds=['window','delta','ridge','hybrid']
        for kind in kinds[i:]+kinds[:i]:
            data['rows'].append(fit(meter,train,test,kind,seed))
            save('gate3_cpython',data)
    meter.finish('gate3_cpython',data)

from common import *
import numpy as np

def windows(split,count=None):
    ids,sha=corpus(split)
    ids=ids[:count].contiguous()
    return ids.cuda(),dict(tokens=ids.numel(),split=split,parquet_sha256=sha,
        token_ids_le_i64_sha256=hashlib.sha256(ids.numpy().tobytes()).hexdigest())
def batches(ids):
    for start in range(0,len(ids),2048):
        labels=ids[start:start+2048]
        b=(len(labels)+511)//512
        y=F.pad(labels,(0,b*512-len(labels)),value=11).reshape(b,512)
        yield F.pad(y[:,:-1],(1,0),value=1),labels
def trace(model,inputs,n):
    states=[]
    seam=model.model.loop_seam
    original=seam.exit
    def capture(*args):
        x=original(*args)
        states.append(x)
        return x
    seam.exit=capture
    try:
        final=model.model(input_ids=inputs,num_loops=4)[0]
        check(len(states)==4,'four seams')
        return torch.stack([x.flatten(0,1)[:n] for x in states+[final]])
    finally: del seam.exit
def state_stats(x,ref):
    norm=lambda a: a.float().square().sum((1,2),dtype=torch.float64)
    h=x[:4].float()
    r=ref[:4].float()
    return torch.cat((norm(h),norm(r),norm(h-r),norm(h[1:]-h[:-1])))
def summarise(stats,states):
    count,nll,kl,agreed=stats
    h,r,err,incr=states[:4],states[4:8],states[8:12],states[12:]
    return dict(tokens=int(count),nll=nll/count,ppl=math.exp(nll/count),kl=kl/count,
        top1_matches=int(agreed),top1_pct=100*agreed/count,drift=np.sqrt(err/r).tolist(),
        state_rms=np.sqrt(h/count/3072).tolist(),step_rms=np.sqrt(incr/count/3072).tolist(),
        relative_change=np.sqrt(incr/h[:-1]).tolist(),step_ratio=np.sqrt(incr[1:]/incr[:-1]).tolist())
def scores(logits,ref,labels):
    q=F.log_softmax(logits.float(),-1)
    p=F.log_softmax(ref.float(),-1)
    nll=-q.gather(1,labels[:,None]).flatten()
    kl=(p.exp()*(p-q)).sum(-1,dtype=torch.float64)
    correct=(logits.argmax(-1)==ref.argmax(-1))
    return torch.stack([torch.ones_like(nll),nll,kl,correct],-1)
def run(s,arm):
    is_base=arm=='bf16'
    full=len(sys.argv)<4 or sys.argv[3]=='full'
    ids,meta=windows('test',None if full else int(sys.argv[3]))
    print(meta)
    check(len(ids)>=16384,'test size')
    model=load(arm,True)
    teacher=None if is_base else Source()['lm_head.weight'].cuda()
    batches_out=[]
    totals=np.zeros(4)
    states=np.zeros(15)
    t0=time.monotonic()
    for i,(inputs,y) in enumerate(batches(ids)):
        x=trace(model,inputs,len(y))
        path=tmp/f'bf16-hidden-{i}.raw'
        if is_base:
            x.cpu().view(torch.int16).numpy().tofile(path)
            ref=x
        else:
            ref=torch.from_numpy(np.fromfile(path,dtype=np.int16)).view(torch.bfloat16).reshape_as(x).cuda()
        st=state_stats(x,ref)
        stats=[]
        for j in range(0,len(y),128):
            sl=slice(j,j+128)
            z=model.lm_head(x[4,sl])
            z0=z if is_base else F.linear(ref[4,sl],teacher)
            stats.append(scores(z,z0,y[sl]))
            del z,z0
        arr=torch.cat(stats).cpu().numpy()
        check(np.isfinite(arr).all(),'nonfinite log prob')
        batch_st=st.cpu().numpy()
        states+=batch_st
        totals+=arr.sum(0)
        batches_out.append(dict(state_sums=batch_st.tolist(),windows=[arr[j:j+512].sum(0).tolist() for j in range(0,len(y),512)]))
        del x,ref
        if i%8==0 or totals[0]==len(ids):
            print(i,int(totals[0]),round(time.monotonic()-t0,2),summarise(totals,states),torch.cuda.max_memory_allocated()/2**20)
            save(f'eval-{arm}.json',dict(**meta,summary=summarise(totals,states),batches=batches_out))
    check(totals[0]==len(ids),'incomplete split')

import math
import torch
import torch.nn.functional as F
from data import check,digest,timed
from textdata import tokens,free,fit_temperature,measure
from models import Source
import turbo

def extract(m,sets,teacher):
    check(len(m.model.layers)==52,"stack")
    states,logits={},{}
    for key,y in sets.items():
        inputs=F.pad(y[:,:-1],(1,0),value=1)
        h=torch.cat([m.model(input_ids=x.cuda(),num_loops=4)[0].flatten(0,1).cpu()
                     for x in inputs.split(4)])
        states[key]=h
        if teacher:
            logits[key]=torch.cat([m.lm_head(t.cuda()).cpu() for t in h.split(32)])
        print("hidden",key,h.shape,teacher)
    return states,logits

def spectrum(e):
    # Singular values via the smaller uncentred Gram matrix.
    vals=torch.linalg.eigvalsh(e@e.T).flip(0).clamp_min(0)
    sv=vals.sqrt()
    def effective(a):
        u=a/a.sum()
        return float((-torch.special.xlogy(u,u).sum()).exp())
    return dict(singular_values=sv.tolist(),cumulative=(vals.cumsum(0)/vals.sum()).tolist(),
                effective_rank=effective(sv),energy_rank=effective(vals),
                dark_fraction=float(e.mean(0).square().sum()/e.square().sum(1).mean()))

def mse(x,e):
    mx,me=x.mean(0),e.mean(0)
    xc,ec=x-mx,e-me
    diag=(xc*ec).sum(0)/xc.square().sum(0).clamp_min(1.e-12)
    gram=xc@xc.T
    reg=.01*gram.trace()/x.shape[1]
    coeff=torch.linalg.solve(gram+reg*torch.eye(len(x)),ec)
    gram_fit=ec.T@(gram@coeff)
    _,u=torch.linalg.eigh((gram_fit+gram_fit.T)*.5)
    arms={"raw_v4_turbo":(),"dark_only":(me,),"diag_affine":(me-mx*diag,diag+1)}
    for r in (16,32):
        a=u[:,-r:].contiguous()
        v=xc.T@(coeff@a)
        arms[f"costar_mse_r{r}"]=(me-(mx@v)@a.T,v,a)
    return arms

def apply(h,params):
    if not params:
        return h
    bias=params[0]
    if len(params)==1:
        return (h.float()+bias).to(h.dtype)
    if len(params)==2:
        return (h.float()*params[1]+bias).to(h.dtype)
    return (h.float()+bias+(h.float()@params[1])@params[2].T).to(h.dtype)

def project(h,w):
    return torch.cat([F.linear(h,block) for block in w.split(8192)],-1)

def predict(h,params,w):
    return torch.cat([project(apply(q.cuda(),params),w).cpu() for q in h.split(32)])

def fit_kl(x,teacher,w,rank,shuffled=False):
    rng=torch.Generator().manual_seed(207+rank)
    d=x.size(1)
    b=torch.zeros(d,device="cuda",requires_grad=True)
    v=(torch.randn(d,rank,generator=rng)/math.sqrt(d)).cuda().requires_grad_()
    u=torch.zeros_like(v,requires_grad=True)
    opt=torch.optim.Adam([{"params":[b],"lr":.003},{"params":[u,v],"lr":.0003}])
    mapping=torch.randperm(len(x),generator=torch.Generator().manual_seed(613)) if shuffled else torch.arange(len(x))
    x=x.cuda()
    trace=[]
    for epoch in range(8):
        total=0.
        for ids in torch.randperm(len(x),generator=rng).split(128):
            opt.zero_grad(set_to_none=True)
            p=teacher[mapping[ids]].cuda().float().log_softmax(1)
            q=project(apply(x[ids],(b,v,u)),w).float().log_softmax(1)
            kl=(p.exp()*(p-q)).sum()/len(ids)
            loss=kl+1.e-5*(u.square().sum()+v.square().sum())
            loss.backward()
            opt.step()
            total+=kl.item()*len(ids)
        trace.append(total/len(x))
    return (b.detach(),v.detach(),u.detach()),trace

def norm(p):
    v,u=p[1].double(),p[2].double()
    return float(((v.T@v)*(u.T@u)).sum().sqrt())

def fit(x,h,teacher,w,report):
    delta=h.double()-x.double()
    report["spectrum"]=spectrum(delta)
    print("effective rank",report["spectrum"]["effective_rank"])
    arms={k:tuple(z.cuda().float() for z in a) for k,a in mse(x.double(),delta).items()}
    cal=report["cal_kl"]={}
    traces=report["optimization"]={}
    for r in (16,32):
        name=f"costar_kl_r{r}"
        params,traces[name]=fit_kl(x,teacher,w,r)
        arms[name]=params
        total=0.
        for batch,gold in zip(predict(x,params,w).split(64),teacher.split(64),strict=True):
            p=gold.cuda().float().log_softmax(1)
            total+=(p.exp()*(p-batch.cuda().float().log_softmax(1))).sum().item()
        cal[name]=total/len(x)
        print(name,cal[name])
    best=report["selected"]=min(cal,key=cal.get)
    b,v,u=arms[best]
    d,rank=v.shape
    def rotate(a):
        q=torch.linalg.qr(torch.randn_like(a)).Q
        return q@torch.linalg.qr(a).R
    arms["orth_null"]=(b,rotate(v),rotate(u))
    perm=torch.randperm(d,device="cuda")
    arms["scramble_null"]=(b,v[perm],u[perm])
    (bs,vs,us),traces["shuffle_null"]=fit_kl(x,teacher,w,rank,True)
    arms["shuffle_null"]=(bs*(b.norm()/bs.norm()),vs,us*(norm(arms[best])/norm((bs,vs,us))))
    report["matched"]={k:[p[1].shape[1],norm(p),p[0].norm().item()] for k,p in arms.items()
                       if k==best or k.endswith("_null")}
    return arms

def trial(s,src,prompt,name,params,rep):
    model,_=src.load("v4",True)
    def prefill():
        return model(input_ids=prompt,use_cache=True,num_loops=4,kv_cache_mode="per_loop",logits_to_keep=1)
    if params:
        model.lm_head.register_forward_pre_hook(lambda layer,args:(apply(args[0],params),))
    warm=prefill()
    pre=prefill()
    turbo.install(model)
    model(input_ids=warm.logits[0,-1].argmax().view(1,1),past_key_values=warm.past_key_values,
          use_cache=True,num_loops=4,kv_cache_mode="per_loop",logits_to_keep=1)
    del warm
    model.model.precompute_loop_conditioning(4)
    logits=[]
    hook=model.lm_head.register_forward_hook(lambda layer,args,out:logits.append(out.clone()))
    runner=src.rt.GraphDecode(model,pre.logits[0,-1].argmax().view(1,1),pre.past_key_values,72)
    hook.remove()
    check(len(logits)==1,"logit trace")
    z=logits[0].flatten()
    for phase,n in (("warmup",8),("decode",64)):
        buf=z.new_empty(n,z.numel())
        ids=[]
        def generate():
            for dest in buf.unbind():
                ids.append(runner.step())
                dest.copy_(z)
        row=timed(s,n,generate)
        generated=torch.cat(ids).flatten()
        check(torch.equal(generated,buf.argmax(1)),"decode parity")
        row.update(phase=phase,arm=name,round=rep,ids=generated.tolist(),prompt=prompt.flatten().tolist())
        print(rep,phase,name,row["tps"],flush=True)

def run(s):
    src=Source("hybrid")
    report=dict(revision=src.revision,quality={})
    sets={name:tokens(src.base.root,report,part,offset,8,256)
          for name,part,offset in (("cal_split","train",32768),("eval_in","test",180224),("eval_ood","math",0))}
    check(len({bytes(row) for y in sets.values() for row in y.numpy()})==24,"duplicate windows")
    with torch.no_grad():
        teacher,_=src.load("bf16")
        gold,refs=extract(teacher,sets,True)
        del teacher
        free()
        torch._C._cuda_clearCublasWorkspaces()
        free()
        report["after_teacher_bytes"]=torch.cuda.memory_allocated()
        check(report["after_teacher_bytes"]==0,"teacher still live")
        model,_=src.load("v4")
        hidden,_=extract(model,sets,False)
        head=model.lm_head
        check(head.bias is None,"head bias")
        q,sc,d,lut=(t.cuda() if t is not None else None for t in head.parts)
        w=torch.cat([head.expand(i,j,d,lut,torch.bfloat16) for i,j in zip(q.split(8192),sc.split(8192),strict=True)])
        del q,sc,d,lut
        check(torch.equal(project(hidden["cal_split"][:128].cuda(),w),head(hidden["cal_split"][:128].cuda())),"expanded head")
        del model,head
        free()
    arms=fit(hidden["cal_split"],gold["cal_split"],refs["cal_split"],w,report)
    with torch.inference_mode():
        for key,params in arms.items():
            cal=predict(hidden["cal_split"],params,w)
            temp=fit_temperature(cal,sets["cal_split"])
            del cal
            for split in ("eval_in","eval_ood"):
                result=measure(predict(hidden[split],params,w),refs[split],sets[split],temp)
                report["quality"].setdefault(split,{})[key]=result
                print(split,key,result["kl"],result["ppl"],flush=True)
        del w,refs,gold,hidden
        free()
        names=list(arms)
        for rep in range(3):
            prompt=F.pad(sets["eval_in"][rep:rep+1,:32],(1,0),value=1).cuda()
            j=(rep*3)%len(names)
            for name in names[j:]+names[:j]:
                trial(s,src,prompt,name,arms[name],rep)
                free()
    return report

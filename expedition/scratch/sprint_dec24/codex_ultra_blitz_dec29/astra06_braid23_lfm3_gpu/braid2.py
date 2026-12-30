"""One independent calibration + evaluation, or its separate-process cold replay."""
from pathlib import Path
import sys, math, hashlib, json, shutil
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import (ROOT,R,H,TEACH,BASE,REL,PRE,check,clear,sha,rt,start,torch,packed,swap,plan)
from transformers import AutoModelForCausalLM
from transformers.initialization import no_init_weights
from safetensors.torch import load_file,save_file
from safetensors import safe_open
import receivers
import numpy as np

def hidden(m,y,cached=False,hook=False):
    x=y.roll(1,1)
    x[:,0]=124894
    states=[]; taps=[]
    if hook:
        handle=m.model.layers[-1].feed_forward.w1.register_forward_pre_hook(
            lambda mod,args:taps.append(args[0].clone()))
    for batch in x.split(4):
        if not cached:
            states.append(m.model(batch,use_cache=False).last_hidden_state)
        else:
            cache=None; seq=[]
            for step in batch.split(1,1):
                o=m.model(step.contiguous(),cache=cache,use_cache=True)
                cache=o.cache
                seq.append(o.last_hidden_state)
            states.append(torch.cat(seq,1))
    if hook:
        handle.remove()
        return torch.cat(states),torch.cat(taps)
    return torch.cat(states)

def logits(m,h):
    return torch.cat([m.lm_head(v) for v in h.flatten(0,1).split(64)])

def score(m,h,labels,pred):
    kl=[]; ce=[]
    for u,v,t in zip(h.flatten(0,1).split(64),pred.split(64),labels.flatten().split(64)):
        p=m.lm_head(u).float().log_softmax(-1)
        q=v.float().log_softmax(-1)
        kl.append((p.exp()*(p-q)).sum(-1,dtype=torch.float64))
        ce.append(-q.gather(1,t[:,None]).double().flatten())
    a,b=[torch.cat(w).view_as(labels).mean(1).tolist() for w in (kl,ce)]
    nll=sum(b)/len(b)
    return dict(kl=sum(a)/len(a),nll=nll,ppl=math.exp(nll),window_kl=a,window_nll=b)

def audit_slots():
    m2=H/'.cache/lfm3-gs20/M2.safetensors'
    slots=load_file(str(m2))
    changed=0
    with safe_open(BASE,framework='pt') as a, safe_open(REL/'model.safetensors',framework='pt') as b:
        check(a.keys()==b.keys(),'layout')
        for k in a.keys():
            x=a.get_tensor(k); y=b.get_tensor(k)
            if k.endswith('.scales_f16'):
                check(torch.equal(slots[k],y),'M2 scales')
                changed+=int(not torch.equal(x,y))
            else: check(torch.equal(x,y),k)
    check(changed==153 and BASE.stat().st_size==(REL/'model.safetensors').stat().st_size,'slots')
    return dict(changed=changed,extra_bytes=0,extra_flops=0,bytes=BASE.stat().st_size)

def covariance(xs,xt,wt):
    # Full unconstrained diagnostic in the final w1 input space on 32 teacher rows.
    x=xs.flatten(0,1).double()
    e=(x-xt.flatten(0,1).double())@wt.double().T
    x=x-x.mean(0); e=e-e.mean(0)
    g=x.T@x/len(x); c=e.T@x/len(x)
    g.diagonal().add_(1e-5*g.diagonal().mean())
    b=torch.linalg.solve(g,-c.T).T
    return dict(rows=len(wt),width=x.size(1),n=len(x),before=e.square().mean().item(),
        after=(e+x@b.T).square().mean().item(),normal_error=(b@g+c).abs().max().item())

def set_scales(mods,scales,arm,seed):
    gen=torch.Generator().manual_seed(seed)
    for k,p in mods.items():
        a,b=scales[k]
        v=a
        if arm in ('m2_cov','braid_obs_m2'): v=b
        if arm=='reflected_null':
            v=(2*a.float()-b.float()).half()
            check(torch.equal(v.float()+b.float(),2*a.float()),'mirror')
        if arm=='shuffled_null':
            idx=torch.randperm(a.numel(),generator=gen).cuda()
            gain=torch.where(a>0,b.float()/a.float(),1.)
            v=(a.float()*gain.flatten()[idx].view_as(a)).half()
        p.scales.copy_(v)

def compare(pred,path,cold):
    check(torch.isfinite(pred).all() and pred.dtype==torch.bfloat16,'logits')
    ary=pred.contiguous().view(torch.int16).cpu().numpy()
    digest=hashlib.sha256(ary).hexdigest()
    rec=dict(sha256=digest,elements=ary.size)
    if not cold:
        ary.tofile(path)
    else:
        saved=torch.from_numpy(np.fromfile(path,dtype=np.int16).reshape(ary.shape))
        fresh=torch.from_numpy(ary)
        diff=0.; errors=0
        for a,b in zip(fresh.split(64),saved.split(64)):
            diff=max(diff,float((a.view(torch.bfloat16).float()-b.view(torch.bfloat16).float()).abs().max()))
            errors+=int((a!=b).sum())
        rec.update(max_abs_diff=diff,bit_errors=errors)
    return rec

@torch.no_grad()
def evaluate(board,name,cold):
    study=plan(name)
    torch.manual_seed(study['seed'])
    stage=ROOT/'.cold'/name
    stage.mkdir(parents=True,exist_ok=True)
    if not cold: check(shutil.disk_usage(stage).free>2_000_000_000,'cold storage')
    out=dict(study=study['study'],arms={},receivers_sha=sha(Path(receivers.__file__)))
    if not cold: out['layout']=audit_slots()
    y=torch.tensor([w['ids'] for w in study['windows']],device='cuda')
    cal,val,test=y.split([48,8,8])
    long={}
    if name=='wiki' and not cold:
        for sz in (256,512):
            long[sz]=torch.tensor([w['ids'] for w in study['supplement'] if len(w['ids'])==sz],device='cuda')
    teacher=AutoModelForCausalLM.from_pretrained(TEACH,dtype=torch.bfloat16,local_files_only=True,trust_remote_code=False).eval().requires_grad_(False).cuda()
    if not cold:
        th,xt=hidden(teacher,cal,hook=True)
        wt=teacher.model.layers[-1].feed_forward.w1.weight[:32].clone()
        vh=hidden(teacher,val)
        lh={s:hidden(teacher,t) for s,t in long.items()}
    hidden(teacher,test[:4,:2],True)
    def run_teacher():
        h=hidden(teacher,test,True)
        return h,logits(teacher,h)
    (target,pred),energy=board.measure(test.numel(),run_teacher)
    rec=dict(power=energy,logits=compare(pred,stage/'oracle_frame',cold),test=score(teacher,target,test,pred))
    if not cold:
        rec['val']=score(teacher,vh,val,logits(teacher,vh))
        rec['supplement']={}
        for sz,t in long.items():
            parts=[score(teacher,h,yy,logits(teacher,h)) for h,yy in zip(lh[sz].split(1),t.split(1))]
            rec['supplement'][sz]=join(parts)
    out['arms']['oracle_frame']=rec
    del teacher,pred
    clear()
    with no_init_weights(): m=packed(BASE)
    swap(m)
    mods={k:p for k,p in m.named_modules() if isinstance(p,rt.Packed)}
    with safe_open(REL/'model.safetensors',framework='pt') as f:
        scales={k:(p.scales.clone(),f.get_tensor(k+'.scales_f16').cuda()) for k,p in mods.items()}
    with safe_open(TEACH/'model.safetensors',framework='pt') as f:
        check(torch.equal(m.lm_head.weight,f.get_tensor('model.embed_tokens.weight').cuda()),'tied teacher')
    weights_path=R/(name+'_receivers.safetensors')
    if cold:
        weights=load_file(str(weights_path),device='cuda:0')
    else:
        z,xs=hidden(m,cal,hook=True)
        weights=receivers.fit(z,th)
        save_file({k:v.cpu().contiguous() for k,v in weights.items()},str(weights_path))
        out['covariance']=covariance(xs,xt,wt)
        del xs,xt,wt,z,th
    out['weights_sha256']=sha(weights_path)
    out['receiver_bytes']={k:v.nbytes for k,v in weights.items()}
    hidden(m,test[:4,:2],True)
    for arm in PRE['braid2']['arms']:
        if arm=='oracle_frame': continue
        set_scales(mods,scales,arm,study['seed'])
        rec={}
        if not cold:
            hv=receivers.apply(hidden(m,val),arm,weights)
            rec['val']=score(m,vh,val,logits(m,hv))
            rec['supplement']={}
            for sz,t in long.items():
                parts=[]
                for yy,tt in zip(t.split(2),lh[sz].split(2)):
                    h=receivers.apply(hidden(m,yy),arm,weights)
                    parts.append(score(m,tt,yy,logits(m,h)))
                rec['supplement'][sz]=join(parts)
        def run():
            z=hidden(m,test,True)
            return z,logits(m,receivers.apply(z,arm,weights))
        (st,pred),energy=board.measure(test.numel(),run)
        rec.update(power=energy,logits=compare(pred,stage/arm,cold),test=score(m,target,test,pred))
        if arm in ('u7_observer','braid_obs_m2','reversed_null'):
            rec['scan']=receivers.apply(st,arm,weights,scan=True)
        out['arms'][arm]=rec
        print(name,cold,arm,rec['test']['kl'],rec['logits'].get('max_abs_diff'),energy['wall_s'],flush=True)
        del st,pred
    return out

def join(parts):
    a=sum([p['window_kl'] for p in parts],[])
    b=sum([p['window_nll'] for p in parts],[])
    return dict(kl=sum(a)/len(a),nll=sum(b)/len(b),ppl=math.exp(sum(b)/len(b)),window_kl=a,window_nll=b)

if __name__=='__main__':
    name,mode=sys.argv[1:]
    check(mode in ('warm','cold'),'mode')
    start(name+'_'+mode,lambda board:evaluate(board,name,mode=='cold'))

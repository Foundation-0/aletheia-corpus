import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ops import T,eye,solve,delta_blocks,cg8,woodbury
from runtime import Meter,save,seeds,rhos,sync,t
import statistics,math

def generate(d,rho,batch,drift):
    def normal(*s):return t.randn(batch,*s,device='cuda')
    x=(math.sqrt(rho)*normal(64,64,1)+math.sqrt(1-rho)*normal(64,64,d))/math.sqrt(d)
    w=normal(1,d,4)+drift*normal(64,d,4).cumsum(1)
    y=x@w+.1*normal(64,64,4)
    q=normal(64,16,d)/math.sqrt(d)
    return q,x.flatten(1,2),y.flatten(1,2),q@w

def trajectory(name,q,x,y,lam,init):
    reg=eye(x)
    a=init*reg
    b=y.new_zeros(x.size(0),x.size(-1),4)
    outputs=[]
    for j,qc in enumerate(q.unbind(1)):
        n=(j+1)*64
        size={'window256':256,'ridge512':512,'full32':4096,'full64':4096}.get(name,64)
        k=x[:,max(0,n-size):n]
        v=y[:,max(0,n-size):n]
        if name=='window256':
            out=(qc@T(k)*math.sqrt(x.size(-1))).softmax(-1)@v
        elif name=='delta':
            # Stable variable step beta=1/max(1,||k||^2)
            beta=k.square().sum(-1,keepdim=True).clamp_min(1).reciprocal()
            da,db=delta_blocks(k,v,beta)
            b=b+T(k)@(db-da@b)
            out=qc@b
        elif name=='linear':
            b=b+T(k)@v
            out=qc@b
        else:
            if size>64:
                a=T(k)@k+(init+lam*min(j+1,size//64))*reg
                b=T(k)@v
            else:
                a=a+T(k)@k+lam*reg
                b=b+T(k)@v
            out=qc@(cg8(a,b) if name=='cg8' else solve(a,b))
        outputs.append(out)
    return t.stack(outputs,1)

def mse(a,b):
    return (a.double()-b.double()).square().mean().item()

def trial(seed,rho,d,drift,lam,init):
    t.manual_seed(seed)
    rows=[]
    for batch in range(4):
        q,x,v,target=generate(d,rho,128,drift)
        p=t.rand(x.shape[:2],device='cuda').argsort(1)
        shuffle=lambda z:z.gather(1,p[...,None].expand_as(z))
        args=(q,x,v)
        fp64=tuple(a.double() for a in args)
        names=['ridge','full32','full64','ridge512','cg8','linear','delta','window256','shuffled_keys','shuffled_values']
        times={}
        errors={}
        for name in names[batch:]+names[:batch]:
            inputs={'full64':fp64,'shuffled_keys':(q,shuffle(x),v),'shuffled_values':(q,x,shuffle(v))}.get(name,args)
            tick=sync()
            pred=trajectory('ridge' if name.startswith('shuffled') else name,*inputs,lam,init)
            times[name]=1000*(sync()-tick)
            errors[name]=mse(pred[:,-1],target[:,-1])
            if name=='ridge': estimate=pred
            if name=='full64': oracle=pred
        rows.append(dict(ms=times,mse=errors,vs_fp64=mse(estimate[:,-1],oracle[:,-1]),trajectory_vs_fp64=mse(estimate,oracle),
                         max_abs_final=(estimate[:,-1]-oracle[:,-1]).abs().max().item()))
    avg=lambda f:statistics.mean(f(row) for row in rows)
    m={k:avg(lambda r:r['mse'][k]) for k in names}
    ms={k:statistics.median(r['ms'][k] for r in rows) for k in names}
    ref_gap=abs(m['ridge']-m['full64'])
    error=avg(lambda r:r['vs_fp64'])
    speed=ms['full32']/ms['ridge']
    gates=dict(mse=m['ridge']<=.01,window=m['ridge']<.5*m['window256'],oracle=ref_gap<=1e-4 and error<=1e-4,
        speed=speed>=2,cg=m['ridge']<=.8*m['cg8'] or (ms['ridge']<=.8*ms['cg8'] and abs(m['ridge']-m['cg8'])<=1e-4),
        shuffled=min(m['shuffled_keys'],m['shuffled_values'])>=.5)
    print(seed,rho,d,m,ms,speed,gates,flush=True)
    return dict(seed=seed,rho=rho,d=d,drift=drift,lam=lam,initial=init,mse=m,median_ms=ms,vs_fp64=error,mse_gap=ref_gap,
                speedup=speed,passes=gates,seminar_window=m['ridge']<.5*m['ridge512'],batches=rows)

def sweep(seed):
    t.manual_seed(seed)
    q,x,y,target=generate(64,.95,16,.001)
    result=[]
    for lam in (1e-8,1e-4,.01,.1):
        oracle=trajectory('full64',q.double(),x.double(),y.double(),lam,0)
        for fn in ['ridge','woodbury']:
            tick=sync()
            try:
                pred=woodbury(q,x,y,lam=lam) if fn=='woodbury' else trajectory('ridge',q,x,y,lam,0)
                ms=1000*(sync()-tick)
                result.append(dict(seed=seed,lam=lam,method=fn,ms=ms,vs_fp64=mse(pred,oracle),
                    final_vs_fp64=mse(pred[:,-1],oracle[:,-1]),final_mse=mse(pred[:,-1],target[:,-1])))
            except t.linalg.LinAlgError as e:
                if lam!=1e-8: raise
                result.append(dict(seed=seed,lam=lam,method=fn,factorization_failure=str(e)))
    return result

if __name__=='__main__':
    meter=Meter()
    data=dict(protocol='512 streams per cell, 4 batches of 128. Median synchronized ms per batch of 64 chunks, final clean MSE. Independent isotropic queries, teacher random walk SD .001/chunk, noise SD .1. Unit discount. Anchor uses constant teacher and only initial ridge.',rows=[],anchor=[],sweep=[])
    for name in ('ridge','full32','full64','delta','cg8','window256'):
        q,x,v,_=generate(64,.95,128,.001)
        trajectory(name,*[z.double() if name=='full64' else z for z in (q,x,v)],1e-4,0)
    for seed in seeds:
        for rho in rhos:
            data['rows'].append(trial(seed,rho,64,.001,1e-4,0))
            save('gate1_streaming',data)
        data['anchor'].append(trial(seed,.95,32,0,0,.01))
        data['sweep'].extend(sweep(seed))
    meter.finish('gate1_streaming',data)

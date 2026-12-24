import sys,json
from pathlib import Path
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
from ops import *
t.set_num_threads(2)

def reference(q,k,v,C,gamma,lam,mode):
    a=0
    s=0*k[:,:1].transpose(-1,-2)@v[:,:1]
    out=[]
    for i in range(k.size(1)):
        x,y=k[:,i:i+1],v[:,i:i+1]
        if i%C==0 and mode!='delta':
            a=gamma*a+lam*eye(k)
            s=gamma*s
        a=a+T(x)@x
        s=s+T(x)@(y-x@s if mode=='delta' else y)
        w=t.linalg.solve(a,s) if mode=='ridge' else s
        out.append(q[:,i:i+1]@w)
    return t.cat(out,1)

def mutate(fn,q,k,v,cuts):
    y=fn(q,k,v)
    err=[]
    for i in cuts:
        changed=[t.cat([x[:,:i],t.randn_like(x[:,i:])],1) for x in (q,k,v)]
        err.append((fn(*changed)[:,:i]-y[:,:i]).abs().max().item())
    return err

def run():
    t.manual_seed(17)
    checks=[]
    for c in (32,64):
        q,k,v=[t.randn(2,2*c,d,dtype=t.float64)/d**.5 for d in (16,16,5)]
        g,l=.83,.01
        for name,fn in [('ridge',lambda *a:ridge(*a,c,g,l)),('woodbury',lambda *a:woodbury(*a,c,g,l,True)),('delta',lambda *a:delta(*a,c)),('linear',lambda *a:linear(*a,c,g))]:
            ref=reference(q,k,v,c,g,l,'ridge' if name=='woodbury' else name)
            diff=(fn(q,k,v)-ref).abs().max().item()
            e=mutate(fn,q,k,v,range(1,2*c))
            checks.append(dict(C=c,op=name,max_abs=diff,cuts=len(e),mutations_max=max(e)))
            if diff>1e-9 or max(e)!=0: raise ValueError(checks[-1])
    ref=ridge(q,k,v,c,g,l)
    a=T(k)@k+.01*eye(k)
    b=T(k)@v
    wrong=t.cholesky_solve(b,T(factor(a)))
    key=t.randn(2,512,16,dtype=t.double)
    key=.95**.5*key[:,:,:1]+.05**.5*key
    y=key@t.randn(2,16,4,dtype=t.double)/4
    shuffled=key[:,t.randperm(512)]
    def fit(x):
        return key@solve(T(x)@x+.01*eye(x),T(x)@y)
    # A positive eigenvalue below FP32 resolution disappears on casting.
    ill=t.tensor([[1.,1.],[1.,1.+1e-9]],dtype=t.double)
    fault={
      'future_leakage':max(mutate(lambda *args:ridge(*args,leak=True),q,k,v,[1,63,65])),
      'wrong_Cholesky_transpose':float((a@wrong-b).abs().max()),
      'broken_decay':float((ref-ridge(q,k,v,c,1,l)).abs().max()),
      'shuffled_keys':float((fit(shuffled)-y).square().mean()),
      'unwhitened_collapse':float((key@(T(key)@y)-y).square().mean()),
      'FP32_conditioning_blowup':int(t.linalg.cholesky_ex(ill.float()).info)}
    thresholds=[1e-4,1e-4,1e-4,.5,.5,0]
    detected={k:v>h for (k,v),h in zip(fault.items(),thresholds)}
    if not all(detected.values()) or t.linalg.cholesky_ex(ill).info or (fit(key)-y).square().mean()>.001:
        raise ValueError(fault)
    args=tuple(t.randn(1,8,4,dtype=t.double,requires_grad=True) for _ in range(3))
    grad={fn.__name__:t.autograd.gradcheck(lambda *x:fn(*x,C=4),args,fast_mode=True) for fn in (ridge,delta,linear)}
    data=dict(checks=checks,mutations=sum(x['cuts'] for x in checks),fault_stats=fault,detected=detected,thresholds=thresholds,gradchecks=grad)
    print(data)
    (root/'cpu_tests.json').write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__': run()

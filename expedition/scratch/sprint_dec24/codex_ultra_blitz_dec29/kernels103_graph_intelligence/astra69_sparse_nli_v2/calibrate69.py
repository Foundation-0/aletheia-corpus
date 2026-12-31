"""FP64 objectives. The hard and smooth veto scores are computed before adding ledger terms."""
from design69 import *
import numpy as np
from scipy.special import expit,logsumexp
from scipy.optimize import minimize

EMPTY=[-1e6,-1e6,-1.,0.]
FLAGS=[[0,0,0],[1,1,0],[1,0,1]]

def odds(raw):
    z=logsumexp(np.array(raw,dtype=np.float64).reshape(-1,5,2,6),axis=-1)
    return z[:,:,0]-z[:,:,1]

def vector(sc,l,name,other=None):
    q=[v/5. for v in sc["q"]]
    if name=="gate":
        return q+[1.]+FLAGS[l]
    rest=[v/5. for v in sc["zero"][0]]+[D.bits(sc["ptr"][4])/50.]+FLAGS[l]
    if name in ("oof","insample"):
        rest.extend(v/10. for v in (other if other is not None else sc["probe"][0]))
    return q+rest+[1.]

def smooth(z,x):
    u=x[:,:5]*(np.logaddexp(z[:5],0.)+.05)+z[5:10]
    a,h,p,r,n=u.T
    e=np.logaddexp(a,h)
    w=-np.logaddexp(np.logaddexp(e,-p),np.logaddexp(n,r))
    remove=-np.logaddexp(e,-r)
    reject=-np.logaddexp(e,-n)
    none=-np.logaddexp(p,np.logaddexp(r,n))
    abstain=np.logaddexp(e,none)
    raw=np.stack((w,remove,reject,abstain),axis=1)
    scores=raw+x[:,5:]@z[10:].reshape(4,4)
    def backward(g):
        gw,gr,gj,gb=g.T
        common=gb*np.exp(e-abstain)-gw*np.exp(e+w)-gr*np.exp(e+remove)-gj*np.exp(e+reject)
        t=gb*np.exp(none-abstain)
        d=np.stack([common*np.exp(a-e),common*np.exp(h-e),
            gw*np.exp(w-p)-t*np.exp(p+none),
            gr*np.exp(remove-r)-gw*np.exp(w+r)-t*np.exp(r+none),
            gj*np.exp(reject-n)-gw*np.exp(w+n)-t*np.exp(n+none)],axis=1)
        return np.r_[expit(z[:5])*(d*x[:,:5]).sum(0),d.sum(0),(x[:,5:].T@g).ravel()]
    return scores,backward

def fit(rows,tape,name,l2,oof):
    data=[]
    for t in rows:
        _,op,sc=tape[t["text"]]
        if op[2]:
            l=D.state(D.prior_ledger(t["prior"]),op)
            held=oof[t["text"]] if name=="oof" else None
            data.append((vector(sc,l,name,held),GOLD[t["cls"]]))
    x,y=zip(*data,strict=True)
    x=np.array(x,dtype=np.float64)
    target=np.eye(4)[list(y)]
    def obj(w):
        if name=="gate":
            scores,grad=smooth(w,x)
        else:
            scores=x@w.reshape(-1,4)
            def grad(g):
                return (x.T@g).ravel()
        lp=scores-logsumexp(scores,axis=1,keepdims=True)
        return (-(lp*target).sum()/len(rows)+l2*(w@w),
                grad((np.exp(lp)-target)/len(rows))+2*l2*w)
    size=PARAMETERS[HEADS.index(name)]
    res=minimize(obj,np.zeros(size),jac=True,method="L-BFGS-B",options=dict(gtol=1e-10,ftol=1e-13,maxiter=500))
    w=res.x.tolist()
    norm=float(abs(res.jac).max())
    need(norm<1e-6,"convergence "+str((name,norm)))
    stats=dict(parameters=size,final=pin(w),last_loss=float(res.fun),iterations=int(res.nit),
               active=len(data),max_grad=norm,l2=l2)
    if name in ("oof","insample"):
        mat=res.x.reshape(18,4)
        stats["norms"]={k:float(np.linalg.norm(mat[i:j])) for k,i,j in [
            ("atomic",0,5),("conjunction",5,9),("nli",0,9),("context",9,13),("probe",13,17),("bias",17,18)]}
    return w,stats

def score(values,w,name):
    batch=[sc for _,op,sc in values if op[2]]
    for _,op,sc in values:
        if not op[2]:
            sc[name]=[EMPTY]*3
    if not batch:
        return
    x=np.asarray([vector(sc,l,name) for sc in batch for l in range(3)],dtype=np.float64)
    z=np.asarray(w)
    if name=="gate":
        # Each state is a row. The matrix contains only exact integer flags and bias.
        v=smooth(z,x)[0]
    else:
        v=np.einsum("ij,jk->ik",x,z.reshape(-1,4),optimize=False)
    for sc,result in zip(batch,v.reshape(-1,3,4).tolist(),strict=True):
        sc[name]=result

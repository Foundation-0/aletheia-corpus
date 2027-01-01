"""Closed-form additive/landmark kernel classification of leave-one-out predictions."""
import argparse
import json
import time
from pathlib import Path
import numpy as np
import torch
from choice.kernel_map import embedding,feature_map,standard,base_score,subtype_coordinate,empirical_scores
from qda import class_mean
from ridge import decorrelate
from projection import encode_weights


def stats(x,y):
    n,d=x.shape
    counts=torch.bincount(y,minlength=1000)
    prior=counts.float()/n
    mean=x.mean(0,dtype=torch.float32)
    sums=torch.zeros((d,1000),device=x.device)
    G=torch.zeros((d,d),device=x.device)
    for i in range(0,n,12288):
        v=(x[i:i+12288].float()-mean).half()
        hot=v.new_zeros((len(v),1000))
        hot.scatter_(1,y[i:i+len(v),None],1)
        sums+=torch.mm(v.T,hot,out_dtype=torch.float32)
        G+=torch.mm(v.T,v,out_dtype=torch.float32)
    G.div_(n)
    B=(sums/n)*prior.rsqrt()
    return G,B,mean,prior


def learn_map(s,y,edges,q,k,global_x=None,sub=None):
    sd=s.float().std(0).clamp_min(.001)
    mu=s.float().mean(0)
    a=(((s.float()-mu)/sd/2).asinh()).half()
    G,B,center,prior=stats(a,y)
    G.diagonal().add_(.12*G.diagonal().clamp_min(.0001))
    V=torch.cholesky_solve(B,torch.linalg.cholesky(G))
    M=B.T@V
    lam,u=torch.linalg.eigh((.5*(M+M.T)).double())
    U=u[:,-q:].float()
    P=((V@U)*lam[-q:].clamp_min(.0001).float().rsqrt()).half()
    param=dict(mean=mu,sd=sd,center=center,P=P)
    z=torch.cat([embedding(v.float(),mu,sd,center,P).half() for v in s.split(8192)])
    if global_x is not None:
        from choice.spatial import global_embedding
        GG,GB,gm,_=stats(global_x,y)
        GG.diagonal().add_(.12*GG.diagonal().clamp_min(.0002)+.00005)
        GV=torch.cholesky_solve(GB,torch.linalg.cholesky(GG))
        gram=GB.T@GV
        lam,U=torch.linalg.eigh((.5*(gram+gram.T)).double())
        axes=(GV@U[:,-96:].float())*lam[-96:].clamp_min(.00001).rsqrt().float()
        scale=(axes.abs().amax(0)/127).clamp_min(1.e-7).half()
        param.update(gaxis=(axes/scale).round().clamp(-127,127).to(torch.int8),gscale=scale,gmean=gm.half())
        gz=torch.cat([global_embedding(v,param).half() for v in global_x.split(8192)])
        z=torch.cat([z*(.72**.5),gz*(.28**.5)],1)
    if sub is not None:
        param.update(submean=sub.float().mean(0),subsd=sub.float().std(0).clamp_min(.0001))
        zz=torch.cat([subtype_coordinate(x,param).half() for x in sub.split(8192)])
        z=torch.cat([z*(.8**.5),zz*(.2**.5)],1)
    gen=torch.Generator(device=s.device).manual_seed(0)
    centers=[]
    for lo,hi in zip(edges[:-1],edges[1:]):
        x=z[lo:hi].float()
        c=x[torch.randperm(len(x),generator=gen,device=x.device)[:k]]
        for _ in range(15):
            ix=(x@c.T).argmax(1)
            hot=x.new_zeros((len(x),k))
            hot.scatter_(1,ix[:,None],1)
            totals=hot.T@x
            norms=totals.norm(dim=1,keepdim=True)
            c=torch.where(norms>1.e-7,totals/norms.clamp_min(1.e-7),c)
        centers.append(c)
    return param,torch.cat(centers).T.contiguous().half()


def mapped(s,pr,g,knots,l,global_x=None,sub=None):
    first=feature_map(s[:1].float(),pr,g,knots,l,None if global_x is None else global_x[:1],None if sub is None else sub[:1])
    out=first.new_empty((len(s),first.shape[1]))
    for lo in range(0,len(s),4096):
        out[lo:lo+4096]=feature_map(s[lo:lo+4096].float(),pr,g,knots,l,
            None if global_x is None else global_x[lo:lo+4096],None if sub is None else sub[lo:lo+4096])
    return out


def calibrate_scores(F,yv,V,B,m,prior,base,reg,primary,emp_base=None):
    M=B.T@V
    M=.5*(M+M.T)
    raw=(torch.mm(F,(V*1024).half(),out_dtype=torch.float32)/1024 - m@V)
    best=-1
    for t in [0.,.85,1.]:
        a,norm=decorrelate(M,prior,t)
        scores=raw@a
        for exponent in [.25,.65]:
            scale=norm.pow(-exponent)
            for off in [0.,.25,.45]:
                w=standard((scores-off*norm)*scale)
                for iso in ([0.,.5,1.] if emp_base is not None else [0.]):
                    v=(1-iso)*base+iso*emp_base if iso else base
                    for blend in [0.,.2,.4]:
                        good=int((((1-blend)*w+blend*v).argmax(1)==yv).sum())
                        if good>best:
                            best=good
                            picked=dict(reg=reg,t=t,exponent=exponent,offset=off,blend=blend,**primary)
                            if emp_base is not None: picked['base_iso']=iso
    return best,picked


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--solution',default='ridge_work.npz')
    p.add_argument('--dir',default='choice')
    p.add_argument('--fixed')
    p.add_argument('--scratch',default='.')
    p.add_argument('--k',type=int,default=6)
    p.add_argument('--q',type=int,default=256)
    p.add_argument('--bits',type=int,default=4)
    p.add_argument('--rotation',action='store_true')
    p.add_argument('--vector-rate',type=float,choices=[1.5,2.,3.])
    p.add_argument('--spatial',action='store_true')
    p.add_argument('--compact-global',action='store_true')
    p.add_argument('--subtype',action='store_true')
    p.add_argument('--empirical',action='store_true')
    p.add_argument('--cooccurrence',action='store_true')
    p.add_argument('--full',action='store_true')
    a=p.parse_args()
    fixed=json.loads(Path(a.fixed).read_text()) if a.fixed else None
    assert not a.full or fixed
    torch.set_num_threads(1)
    torch.set_float32_matmul_precision('high')
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    t0=time.monotonic()
    y=np.load(Path(a.scratch)/'fit_score_labels.npy').astype(int)
    order=np.argsort(y,kind='stable')
    edges=np.r_[0,np.cumsum(np.bincount(y,minlength=1000))]
    s=torch.from_numpy(np.load(Path(a.scratch)/'fit_scores.npy')).cuda()[torch.from_numpy(order).cuda()]
    yt=torch.from_numpy(y[order]).cuda()
    with np.load(a.solution) as d:
        M,prior=[torch.from_numpy(d[k]).cuda() for k in ['M','prior']]
        cfg=json.loads(str(d['config']))
        if 'base_scale' in d:
            baseA=torch.from_numpy(d['base_scale']).cuda()
            baseb=torch.from_numpy(d['base_bias']).cuda()
        else:
            baseA,norm=decorrelate(M,prior,cfg['t'])
            baseA=(baseA*norm.pow(-cfg['gamma'])).half()
            baseb=-cfg['offset']*norm.pow(1-cfg['gamma'])
    if not fixed:
        with np.load(Path(a.scratch)/'eval_scores.npz') as ev:
            sv=torch.from_numpy(ev['s']).cuda()
            yv=torch.from_numpy(ev['y']).cuda()
        base=standard(base_score(sv,baseA,baseb))
    q,k=(fixed['q'],fixed['k']) if fixed else (a.q,a.k)
    gx=gv=None
    spatial=fixed.get('spatial',False) if fixed else a.spatial
    cooc=fixed.get('cooccurrence',False) if fixed else a.cooccurrence
    if spatial:
        from spatial_cache import read
        gx=read(['fit','dev','extra'] if a.full else ['fit'])[torch.from_numpy(order).cuda()]
        if not fixed: gv=read(['dev'])
        if cooc:
            from choice.cooccurrence import expand
            gx=torch.cat([expand(t) for t in gx.split(2048)])
            if not fixed: gv=torch.cat([expand(t) for t in gv.split(2048)])
    st=svt=None
    subtype=fixed.get('subtype',False) if fixed else a.subtype
    if subtype:
        st=torch.from_numpy(np.load(Path(a.scratch)/'fit_subtype.npy')).cuda()[torch.from_numpy(order).cuda()]
        if not fixed: svt=torch.from_numpy(np.load(Path(a.scratch)/'eval_subtype.npy')).cuda()
    params,landmarks=learn_map(s,yt,edges,q,k,gx,st)
    compact_global=fixed.get('compact_global',False) if fixed else a.compact_global
    if compact_global:
        assert spatial
        params['compactg']=torch.ones((),device=s.device)
    empirical=fixed.get('empirical',False) if fixed else a.empirical
    emp_base=None
    if empirical:
        from empirical import fit_table
        params['iso']=fit_table(s,yt,params['mean'],params['sd'])
        if not fixed: emp_base=standard(empirical_scores((sv-params['mean'])/params['sd'],params['iso']))
    best=-1
    knots=[-3.,-1.6,-.8,0.,.8,1.7,3.3,6.5,12.]
    modes=[(fixed['gamma'],fixed['spline'],fixed['landmark'])] if fixed else [(5.,True,True),(10.,True,True),(6.,True,False)]
    for gamma,spline,use_l in modes:
        u=knots if spline else []
        l=landmarks if use_l else landmarks.new_empty(0)
        xt=mapped(s,params,gamma,u,l,gx,st)
        G,B,m,prior=stats(xt,yt)
        del xt
        std=G.diagonal().clamp_min(.001)
        if not fixed:
            F=mapped(sv,params,gamma,u,l,gv,svt)
        for r in ([fixed['reg']] if fixed else [.0005,.008,.05,.3]):
            C=G.clone()
            C.diagonal().add_(r*std+.00003)
            for jitter in [0.,.0003,.003,.03]:
                if jitter: C.diagonal().add_(jitter)
                L,info=torch.linalg.cholesky_ex(C)
                if not int(info): break
            if int(info): raise ValueError('kernel covariance is not positive definite')
            V=torch.cholesky_solve(B,L)
            primary=dict(gamma=gamma,spline=spline,landmark=use_l,q=q,k=k,bits=a.bits)
            if spatial: primary['spatial']=True
            if cooc: primary['cooccurrence']=True
            if compact_global: primary['compact_global']=True
            if subtype: primary['subtype']=True
            if empirical: primary['empirical']=True
            if fixed:
                good,policy=0,fixed
            else:
                good,policy=calibrate_scores(F,yv,V,B,m,prior,base,r,primary,emp_base)
            if good>best:
                best,best_policy=good,policy
                MM=B.T@V
                A,norm=decorrelate(.5*(MM+MM.T),prior,policy['t'])
                W=(V@A)*norm.pow(-policy['exponent'])
                b=-policy['offset']*norm.pow(1-policy['exponent'])
                bestW,bestbias,bestmean=W,b,m
                best_metric=G if (a.rotation or (fixed and fixed.get('rotation'))) else None
        print('kernel',gamma,spline,use_l,'best',best,best_policy,round(time.monotonic()-t0,2))
    policy=best_policy
    gain=min(1.,4./float(bestW.abs().max().clamp_min(.00001)))
    bestW=bestW*gain
    bestbias=bestbias*gain
    if a.rotation or (fixed and fixed.get('rotation')):
        from rotate_quant import encode
        best_metric=best_metric.clone()
        best_metric.diagonal().add_(.004*best_metric.diagonal().clamp_min(.002)+.0001)
        L=torch.linalg.cholesky(best_metric)
        vq=policy.get('vector_rate',a.vector_rate)
        if vq:
            from vector_quant import encode as vector_encode
            packed,Q,bias=vector_encode(bestW,bestmean,vq,L,block=96)
            policy['vector_rate']=vq
        else:
            packed,Q,bias=encode(bestW,bestmean,policy['bits'],L,block=48)
        policy['rotation']=True
    else:
        packed,Q,bias=encode_weights(bestW,bestmean,policy['bits'],128)
    # Row scale 1024 matches the packed matrix-vector routine.
    packed['bias']+=1024*bestbias.cpu().numpy()
    dest=Path(a.dir)
    np.savez(dest/'kernel_head.npz',**packed)
    l=landmarks if policy['landmark'] else landmarks.new_empty(0)
    u=knots if policy['spline'] else []
    data={k:v.cpu().numpy() for k,v in params.items()}
    data.update(landmarks=l.cpu().numpy(),knots=np.asarray(u),gamma=policy['gamma'],
                blend=policy['blend'],baseA=baseA.cpu().numpy(),baseb=baseb.cpu().numpy())
    if empirical: data['base_iso']=policy['base_iso']
    if cooc: data['cooccurrence']=True
    np.savez(dest/'kernel.npz',**data)
    if not fixed:
        F=mapped(sv,params,policy['gamma'],u,l,gv,svt)
        pred=standard(torch.mm(F,Q,out_dtype=torch.float32)/1024+
                      torch.from_numpy(packed['bias']).cuda()/1024)
        if empirical:
            bmix=policy['base_iso']
            base=(1-bmix)*base+bmix*emp_base
        pred=(1-policy['blend'])*pred+policy['blend']*base
        print('quantized kernel dev',int((pred.argmax(1)==yv).sum()),len(yv))
        Path('kernel_config.json').write_text(json.dumps(policy,indent=2)+'\n')


if __name__=='__main__':
    with torch.inference_mode():
        main()

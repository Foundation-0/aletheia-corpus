"""Development comparisons and fixed final refitting."""
import argparse, json, shutil
from pathlib import Path
import numpy as np
import torch
from solver import Data,D,train,log,scores
from quant import quant,pack

def performance(pred,y):
    tests=pred.topk(5,1).indices==y[:,None]
    return '%.3f/%.3f'%(tests[:,0].sum().item()*100/len(y),tests.sum().item()*100/len(y))

def scale(sig,cnt,p,beta):
    # Normalize class scores using training moments and mild frequency adjustment.
    return (sig.mean()/sig)**p*(cnt.float().mean()/cnt)**beta

def evaluate(V,data,W,sig,name):
    pred=torch.mm(V,W.half(),out_dtype=torch.float)
    yy=data.test
    for beta in (0.,.24):
        log(name,'beta',beta,*[performance(pred*scale(sig,data.counts,p,beta),yy)
                for p in (.8,1.,1.2,1.4,1.6,1.8)])

def deliver(path,full,mean,par,adjust):
    src=Path('choice') if full else Path('.')
    dest=Path(path)
    dest.mkdir(exist_ok=True)
    for key in ('model.py','words.npz'):
        shutil.copyfile(src/key,dest/key)
    q=pack(par['ids'])
    col=par['col']*adjust
    a=dict(q=q,mean=mean,row=par['row'],table=par['table'],col=col)
    np.savez(dest/'linear.npz',**{key:v.contiguous().cpu().numpy() for key,v in a.items()})
    size=sum((dest/f).stat().st_size for f in ['linear.npz','model.py','words.npz'])
    log('export',path,size)
    assert size+131072<64*2**20

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('stage',choices=['small','base','full'])
    ap.add_argument('--lam',type=float,default=2.)
    ap.add_argument('--cfg',nargs='+',default=['5,10,3072'])
    ap.add_argument('--margin',type=float,default=.4)
    ap.add_argument('--competition',type=float,default=0.)
    ap.add_argument('--taper',type=float,default=0.)
    ap.add_argument('--mine')
    ap.add_argument('--power',type=float,default=1.35)
    ap.add_argument('--beta',type=float,default=0.)
    ap.add_argument('--multiple',action='store_true')
    ap.add_argument('--compare',action='store_true')
    ap.add_argument('--out')
    ap.add_argument('--export',type=int,default=0)
    a=ap.parse_args()
    torch.manual_seed(0)
    torch.set_grad_enabled(False)
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    cfg=[]
    for item in a.cfg:
        wp,wn,k=item.split(',')
        cfg.append((float(wp),float(wn),int(k)))
    full=a.stage=='full'
    if full:
        assert not a.multiple and not a.compare and len(cfg)==1 and a.out=='submission'
    data=Data(a.stage)
    if full:assert data.n==1281167
    first=None
    if a.mine:
        wp,wn,k=a.mine.split(',')
        first=(float(wp),float(wn),int(k))
    A,m,plain,models=train(data,a.lam,cfg,a.margin,first,a.competition,a.taper)
    if not full:
        V=scores(data,m)
        evaluate(V,data,*plain,'plain')
        for key,(W,sig) in zip(cfg,models):
            evaluate(V,data,W,sig,key)
    for j in (range(len(cfg)) if a.multiple else [a.export]):
        W,sig=models[j]
        if a.compare:
            for bits in (2,3,4):
                par,Q=quant(W,bits)
                evaluate(V,data,Q,sig,f'round{bits}')
        par,Q=quant(W,3,A)
        adjust=scale(sig,data.counts,a.power,a.beta)
        if not full:
            evaluate(V,data,Q,sig,f'Q3-{j}')
            log('selected',cfg[j],performance(torch.mm(V,Q.half(),out_dtype=torch.float)*adjust,data.test))
        if a.out:
            path=a.out+'_%d'%j if a.multiple else a.out
            deliver(path,full,m,par,adjust)
    if full:
        counts=data.counts.tolist()
        assert sum(counts)==data.n and len(counts)==1000
        Path('full-fit.json').write_text(json.dumps(dict(seed=0,n=data.n,counts=counts))+'\n')
    log('finished')
if __name__=='__main__':main()

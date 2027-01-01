"""Estimate equal-prior class offsets and boundary odds on training leave-one-out responses."""
import argparse
from pathlib import Path
import numpy as np
import torch
from choice.kernel_map import KernelDecision,standard
from choice.density import Density,joint_embedding
from density_fit import DenseHead


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--dir',required=True)
    p.add_argument('--scratch',default='.')
    p.add_argument('--full',action='store_true')
    a=p.parse_args()
    torch.set_num_threads(1)
    torch.set_float32_matmul_precision('high')
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    root,dest=Path(a.scratch),Path(a.dir)
    y=np.load(root/'fit_score_labels.npy').astype('i8')
    rng=np.random.default_rng(0)
    order=rng.permutation(len(y))
    byclass=order[np.argsort(y[order],kind='stable')]
    edge=np.r_[0,np.cumsum(np.bincount(y,minlength=1000))]
    sel=np.sort(np.concatenate([byclass[lo:min(hi,lo+512)] for lo,hi in zip(edge[:-1],edge[1:])]))
    labels=torch.from_numpy(y[sel]).cuda()
    def take(name): return torch.from_numpy(np.load(root/name,mmap_mode='r')[sel]).cuda()
    s,h=take('fit_scores.npy'),take('appearance.npy')
    k=KernelDecision(dest,'cuda')
    k.head=DenseHead(k.head)
    den=Density(dest/'density.npz','cuda',k.params)
    g=torch.arange(len(den.book),device='cuda')[None,:]
    proto=den.book[g,den.codes.long()].reshape(len(den.codes),-1)
    gx=st=None
    if 'gaxis' in k.params:
        from spatial_cache import read
        gx=read(['fit','dev','extra'] if a.full else ['fit'])[torch.from_numpy(sel).cuda()]
    if 'submean' in k.params: st=take('fit_subtype.npy')
    temperatures=[.65,1.,1.6]
    mass=torch.zeros((len(temperatures),1000),device='cuda')
    pos=torch.zeros((1000,96),device='cuda')
    neg=torch.zeros_like(pos)
    def add(table,ids,values):
        bins=((values+6)*8).floor().clamp(0,95).long()
        where=(ids*96+bins).flatten()
        table.view(-1).scatter_add_(0,where,torch.ones_like(where,dtype=torch.float32))
    for lo in range(0,len(s),256):
        end=min(lo+256,len(s))
        x=s[lo:end].float()
        z=joint_embedding(x,h[lo:end],den.param,den.mix)
        v=(den.tau*(z@proto.T).float()*den.norm+den.logw).view(len(x),1000,-1).logsumexp(2)
        p=k(x,None if gx is None else gx[lo:end],None if st is None else st[lo:end])
        pred=standard((1-den.blend)*standard(p)+den.blend*standard(v))
        for j,t in enumerate(temperatures): mass[j]+=(pred/t).softmax(1).sum(0)
        vals,classes=pred.topk(16,1)
        lab=labels[lo:end]
        hit=(classes[:,0]==lab)
        actual=pred.gather(1,lab[:,None]).view(-1)
        add(pos,lab,actual-torch.where(hit,vals[:,1],vals[:,0]))
        add(neg,classes[hit,1:],vals[hit,1:]-vals[hit,:1])
        second=(classes[:,1]==lab)
        add(neg,classes[second,0],vals[second,0]-vals[second,1])
    out={}
    for j,t in enumerate(temperatures):
        out['prior'+str(j)]=-t*(mass[j]/mass[j].mean()).clamp_min(.01).log()
    loc=(torch.arange(96,device='cuda')+.5)/8-6
    for j,width in enumerate([.45,1.,1.8]):
        weights=(-.5*(loc/width).square()).exp()
        yes=pos@weights
        no=neg@weights
        # Shrink rare near-tie estimates toward the common odds at the boundary.
        z=(yes+.22*yes.mean()).log()-(no+.22*no.mean()).log()
        out['boundary'+str(j)]=(z-z.mean()).clamp(-2.,2.)
    out['joint']=.5*out['prior1']+.5*out['boundary1']
    for name in out: out[name]=(out[name]-out[name].mean()).clamp(-2.5,2.5).half().cpu().numpy()
    np.savez(dest/'bias.npz',**out)
    print('class offsets from',len(sel),'training responses')


if __name__=='__main__':
    with torch.inference_mode(): main()

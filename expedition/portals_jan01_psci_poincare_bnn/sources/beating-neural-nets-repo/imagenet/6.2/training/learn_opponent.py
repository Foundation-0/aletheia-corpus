"""Fit the color-gradient/self-similarity vocabulary and its spatial region vocabulary."""
import argparse
from pathlib import Path
import numpy as np
import torch
from choice.opponent import local_patches,mirror_op,OpponentEncoder
from choice.local_features import pyramid_sizes
from choice.encoding import Encoder,region_input,region_perm
from learn_words import parity_pca,fit_gmm


def main():
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=['patch','region'])
    a=p.parse_args()
    torch.manual_seed(0)
    torch.set_num_threads(1)
    torch.set_float32_matmul_precision('high')
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    gen=torch.Generator(device='cuda').manual_seed(0)
    samples=[]
    if a.mode=='region':
        base=Encoder('choice')
        enc=OpponentEncoder(base,'choice','cuda')
    for j,p in enumerate(sorted(Path('patch_sample').glob('*.npy'))):
        pics=torch.from_numpy(np.load(p)).cuda()
        for batch in pics.split(12):
            if a.mode=='patch':
                for take,(_,_,v) in zip([23,20,17,14,12,9,5],local_patches(batch,pyramid_sizes(*batch.shape[1:3]))):
                    ix=torch.randint(v.shape[1],(len(v),take),device='cuda',generator=gen)
                    samples.append(v[torch.arange(len(v),device='cuda')[:,None],ix].flatten(0,1))
            else:
                _,maps=enc.maps(batch,False)
                v=region_input(maps,base.masks)
                ix=torch.multinomial(base.rgeo[0].float().expand(len(v),-1),20,replacement=True,generator=gen)
                samples.append(v[torch.arange(len(v),device='cuda')[:,None],ix].flatten(0,1))
        if j%64==0: print(a.mode,j)
    raw=torch.cat(samples)
    samples.clear()
    if a.mode=='patch':
        perm,d,k,file=mirror_op(),72,384,'opponent'
    else:
        perm,d,k,file=region_perm([256,192,384]),120,192,'opregion'
    P,bias,signs=parity_pca(raw,perm,d)
    x=(raw@P.half()).float()+bias
    mu,var,prior=fit_gmm(x,signs,k)
    par=dict(P=P,bias=bias,signs=signs,mu=mu,var=var,prior=prior)
    np.savez('choice/'+file+'.npz',**{k:v.cpu().numpy() for k,v in par.items()})


if __name__=='__main__':
    with torch.inference_mode(): main()

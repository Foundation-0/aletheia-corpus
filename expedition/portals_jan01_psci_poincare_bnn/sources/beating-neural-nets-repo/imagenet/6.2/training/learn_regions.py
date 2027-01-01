"""Learn the distribution of multi-window visual-word histograms on fit images."""
import sys
import time
from pathlib import Path

import numpy as np
import torch
from choice.encoding import Encoder, region_perm
from learn_words import parity_pca, fit_gmm


def main():
    torch.manual_seed(0)
    torch.set_num_threads(1)
    torch.set_float32_matmul_precision('high')
    enc = Encoder('choice')
    gen = torch.Generator(device='cuda').manual_seed(0)
    chunks = []
    t = time.monotonic()
    for j,p in enumerate(sorted(Path('patch_sample').glob('*.npy'))):
        pics = torch.from_numpy(np.load(p)).cuda()
        for batch in pics.split(16):
            _,reg = enc.local(batch,global_features=False)
            wt = enc.rgeo[0].float()
            ix = torch.multinomial(wt.expand(len(batch),-1),24,replacement=True,generator=gen)
            chunks.append(reg[torch.arange(len(batch),device='cuda')[:,None],ix].flatten(0,1))
        if j%32==0:
            print('regional sample',j,round(time.monotonic()-t,2))
    raw = torch.cat(chunks)
    chunks.clear()
    perm = region_perm([m.k for m in enc.words])
    P,bias,signs = parity_pca(raw,perm,120)
    x = (raw @ P.half()).float() + bias
    mu,var,prior = fit_gmm(x,signs,192)
    data = dict(P=P,bias=bias,signs=signs,mu=mu,var=var,prior=prior)
    np.savez('choice/region.npz',**{k:v.cpu().numpy() for k,v in data.items()})
    print('region words ready',time.monotonic()-t)


if __name__=='__main__':
    with torch.inference_mode():
        main()

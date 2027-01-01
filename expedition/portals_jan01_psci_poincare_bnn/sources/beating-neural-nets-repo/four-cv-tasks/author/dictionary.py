"""Fit and freeze the unsupervised PCA/GMM transforms. Input from prepare.py."""
from model import *
from vocab import fit,gather,sample
if __name__=='__main__':
    torch.manual_seed(0)
    k=Kernels()
    im=sample()
    out={}
    for i,(sd,cd,col,sp) in enumerate(((60,16,.65,.25),(68,8,.95,.28))):
        raw=gather(im,k,count=32768,mode=PARAMS[i][0])
        v=fit(raw,sd,cd,color=col,spatial=sp,k=512,it=48)
        for name,a in v.items():
            out[f'{i}_{name}']=a.contiguous().cpu().numpy()
        del raw
    np.savez('words.npz',**out)

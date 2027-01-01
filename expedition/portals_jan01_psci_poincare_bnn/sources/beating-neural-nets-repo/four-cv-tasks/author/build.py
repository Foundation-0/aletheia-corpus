"""One feature cache shard per GPU. Rows addressed by their position in the chosen split."""
import os,sys,time
import dataio,reader
import numpy as np
import torch
from quant import pack6,unpack6
from model import Kernels,features,vocabulary

D=163840
WIDTH=D*3//4
# Quantizer for temporary training descriptors
F_SCALE=(D**.5)*5.5
def ids(full=False):
    idx=dataio.index()
    return np.concatenate([idx[k] for k in (('fit','dev','extra') if full else ('fit','dev'))])

def encode_chunk(g,rows,file,dest,params=None,weight=.85,dual=False):
    gen=reader.stream(rows,n=32,params=params,dual=dual)
    first=next(gen)
    k=Kernels()
    v=vocabulary(np.load(file,allow_pickle=False))
    print('GPU',g,'rows',len(rows),rows[:3],rows[-3:])
    start=time.time()
    import itertools
    done=0
    for j,(i,arr) in enumerate(itertools.chain([first],gen)):
        x=torch.as_tensor(arr,device='cuda')
        # Two-view training is equivalent to the original base pass followed by
        # the blend pass, including the intermediate 6-bit rounding.
        if dual:
            full=features(k,x[:,0].contiguous(),v)
            full=(full*F_SCALE).round_().clamp_(-31,31)/F_SCALE
            other=features(k,x[:,1].contiguous(),v)
            z=torch.nn.functional.normalize(full+.85*other,dim=1)
        else:
            z=features(k,x,v)
        if params is not None and not dual:
            old=torch.as_tensor(dest[i:i+len(x)],device='cuda')
            full=unpack6(old).float()/F_SCALE
            z=torch.nn.functional.normalize(full+weight*z,dim=1)
        q=(z*F_SCALE).round_().clamp_(-31,31).char()
        u=pack6(q)
        if j==0:
            assert torch.equal(unpack6(u),q)
            print(g,'rms',z.square().mean().sqrt().item(),'error',float((z-q.float()/F_SCALE).norm()/z.norm()))
        dest[i:i+len(x)] = u.cpu().numpy()
        done+=len(x)
        if j%1024==1023 or done==len(rows):
            print('GPU%d %d / %d at %.1f s, %.1f images/s'%(g,done,len(rows),time.time()-start,done/(time.time()-start)))
    assert done==len(rows)

def extract(g,stage,blend=False,third=False,dual=False):
    torch.set_grad_enabled(False)
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    if stage=='extra':
        rows=dataio.index()['extra']
        vocab='choice/words.npz'
    else:
        rows=ids()
        vocab='words.npz'
        if stage=='small':
            rows=np.concatenate([rows[:65536],dataio.index()['dev']])
    part=np.array_split(rows,2)[g]
    path=f'{stage}{g}.cache'
    dest=np.memmap(path,np.uint8,'r+' if blend else 'w+',shape=(len(part),WIDTH))
    params=None
    if blend or third or dual:
        n0=0 if stage!='extra' else len(ids())
        draws=np.random.default_rng(0).random((n0+len(rows),4))
        # The last view complements the first, with opposite rotation and more of the full frame.
        if third:
            draws[:,0]=1.-draws[:,0]
            draws[:,1]=2.-draws[:,1]
            draws[:,2]=.95-.75*draws[:,2]
            draws[:,3]=1.-draws[:,3]
        params=np.array_split(draws[n0:],2)[g]
    encode_chunk(g,part,vocab,dest,params,.55 if third else .85,dual)
    dest.flush()
    print('saved',path,dest.nbytes)

if __name__=='__main__':
    extract(int(sys.argv[1]),sys.argv[2],'--blend' in sys.argv,'--third' in sys.argv,'--dual' in sys.argv)

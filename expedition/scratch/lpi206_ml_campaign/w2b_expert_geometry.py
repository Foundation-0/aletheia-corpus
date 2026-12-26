#!/usr/bin/env python3
"""Expert zero complete delta spectra and sampled-coordinate cross-expert cosines."""
import json, sys
from pathlib import Path
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent))
from decode_inkling2_full24 import File, BASE, FINAL
R=Path(__file__).resolve().parent; a,b=File(BASE),File(FINAL)
lut=np.array([0,.5,1,1.5,2,3,4,6,0,-.5,-1,-1.5,-2,-3,-4,-6],dtype=np.float32)
def e4(x):
    x=np.asarray(x,dtype=np.uint8); e=((x>>3)&15).astype(np.int32); m=(x&7).astype(np.float32)
    val=np.where(e==0,np.ldexp(m/8,-6),np.ldexp(1+m/8,e-7)); val=np.where((x&128)!=0,-val,val)
    if np.any((e==15)&((x&7)==7)): raise ValueError('FP8 NaN')
    return val.astype(np.float32)
def expert(f,n,e,fmt):
    E,M,K=f.h[n]['shape']; sc=n+'_scale'; sb=int(np.prod(f.h[sc]['shape'][1:])); wb=M*K
    raw=np.frombuffer(f.read(n,e*wb,wb),np.uint8); s=np.frombuffer(f.read(sc,e*sb,sb),np.uint8)
    if fmt=='nvfp4':
        g=f.floats(n+'_amax')[e]/f.floats(n+'_outer_scale_denominator')[0]
        q=np.empty(raw.size*2,dtype=np.uint8); q[0::2]=raw&15; q[1::2]=raw>>4
        return (lut[q].reshape(-1,16)*(e4(s)*np.float32(g))[:,None]).reshape(M,K*2)
    if np.any(s==255): raise ValueError('UE8M0 NaN')
    return (e4(raw).reshape(-1,32)*np.ldexp(np.ones(len(s),np.float32),s.astype(np.int32)-127)[:,None]).reshape(M,K)
def save(x): (R/'w2b_expert_geometry.json').write_text(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n')
out={'sample_experts':[],'cross_expert':None,'note':'MXFP8 row-32 interpretation provisional'}
# fixed equally spaced coordinates, not a full cosine matrix
n='model.llm.layers.0.mlp.experts.w13_weight'; idx=np.linspace(0,2304*2304-1,8192,dtype=np.int64); xs=[]; ys=[]
for e in range(128):
    xs.append(expert(a,n,e,'nvfp4').ravel()[idx]); ys.append(expert(b,n,e,'nvfp4').ravel()[idx])
x=np.array(xs); y=np.array(ys); x/=np.linalg.norm(x,axis=1)[:,None]; y/=np.linalg.norm(y,axis=1)[:,None]; cm=x@y.T
out['cross_expert']={'layer':0,'projection':'w13','coordinate_count':len(idx),'coordinate_scheme':'equally spaced deterministic','mean_diagonal_cosine':float(np.mean(np.diag(cm))),'max_off_diagonal_cosine':float(np.max(cm-np.eye(128)*2)),'diagonal_argmax_count':int(np.sum(np.argmax(cm,axis=1)==np.arange(128))),'matrix':cm.tolist()}; save(out); print('cross',flush=True)
for layer in (0,6,12,20,23):
    n=f'model.llm.layers.{layer}.mlp.experts.w13_weight'; fmt='nvfp4' if layer<20 else 'mxfp8'; d=expert(b,n,0,fmt)-expert(a,n,0,fmt)
    sv=np.linalg.svd(d,compute_uv=False).astype(np.float64); z=sv*sv; p=z/z.sum(); p=p[p>0]
    out['sample_experts'].append({'layer':layer,'expert':0,'projection':'w13','shape':list(d.shape),'dtype':'float32 dequant, float32 LAPACK','effective_rank_energy':float(np.exp(-np.sum(p*np.log(p)))),'participation_ratio':float(1/np.sum(p*p)),'top1_energy':float(p[0]),'top8_energy':float(p[:8].sum()),'top32_energy':float(p[:32].sum())}); save(out); print(layer,flush=True)

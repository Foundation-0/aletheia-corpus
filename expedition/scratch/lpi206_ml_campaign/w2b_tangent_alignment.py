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
out={}
n='model.llm.layers.0.mlp.experts.w13_weight'; idx=np.linspace(0,2304*2304-1,8192,dtype=np.int64); xs=[]; ys=[]
for e in range(128):
    xs.append(expert(a,n,e,'nvfp4').ravel()[idx]); ys.append(expert(b,n,e,'nvfp4').ravel()[idx])
x=np.array(xs,dtype=np.float64); y=np.array(ys,dtype=np.float64); x/=np.linalg.norm(x,axis=1)[:,None]; y/=np.linalg.norm(y,axis=1)[:,None]; c=np.sum(x*y,axis=1); tangent=y-c[:,None]*x; tangent/=np.linalg.norm(tangent,axis=1)[:,None]
gram=tangent@tangent.T; n=len(gram); stat=float((gram.sum()-n)/(n*(n-1))); rng=np.random.default_rng(207); count=0; draws=20000
for _ in range(draws):
    signs=rng.choice(np.array([-1.,1.]),size=n); v=float((signs@gram@signs-n)/(n*(n-1))); count+=v>=stat-1e-15
out={'method':'8192 evenly spaced coordinates, expertwise tangent, uncentered pair cosine; independently sign-flipped experts','layer':0,'projection':'w13','mean_tangent_pair_cosine':stat,'null_p_one_sided':(count+1)/(draws+1),'draws':draws,'seed':207,'caveat':'common linear rotations can induce weakly correlated tangents on unrelated inputs; this is not a general test of shared rotations'}
(R/'w2b_tangent_alignment.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')

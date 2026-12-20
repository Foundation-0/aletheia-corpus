#!/usr/bin/env python3
"""Streaming checkpoint scan. Float64 reductions; MX scale layout remains provisional.
Builds a small CPU C kernel in a temporary directory. No GPU is used.
"""
import argparse
import ctypes
import json
import math
import os
import struct
import subprocess
import tempfile
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
HUB = Path.home() / '.cache/huggingface/hub'
BASE = HUB/'models--thinkingmachines--Inkling-2-Mini-Base/snapshots/b733a3f3232b24bf3f8015d80ca16705d972d40a/model-00001-of-00001.safetensors'
FINAL = HUB/'models--thinkingmachines--Inkling-2-Mini/snapshots/c9d028302cd0f035fdf8e7e91f089a4ce94d2195/model-00001-of-00001.safetensors'
C = r'''
#include <stdint.h>
#include <math.h>
static double fp8(int n) {
 int sign=(n&128)?-1:1, e=(n>>3)&15, m=n&7;
 if(e==15 && m==7) return NAN;
 return sign*(e ? ldexp(1.0+m/8.0,e-7) : ldexp(m/8.0,-6));
}
int scan(const uint8_t*a,const uint8_t*b,const uint8_t*sa,const uint8_t*sb,long blocks,int nv,double ga,double gb,int swap,double*out) {
 const double lut[16]={0,.5,1,1.5,2,3,4,6,0,-.5,-1,-1.5,-2,-3,-4,-6};
 double table[256]; for(int i=0;i<256;i++) table[i]=fp8(i);
 double aa=0,bb=0,ab=0,dd=0,ss=0,cc=0,cr=0,flips=0;
 int width=nv?16:32;
 for(long j=0;j<blocks;j++) {
  double s0=nv?table[sa[j]]*ga:ldexp(1.,(int)sa[j]-127);
  double s1=nv?table[sb[j]]*gb:ldexp(1.,(int)sb[j]-127);
  if(!isfinite(s0)||!isfinite(s1)||( !nv && (sa[j]==255||sb[j]==255))) return 1;
  double v00=0,v11=0,v01=0; int nf=0;
  for(int k=0;k<width;k++) {
   int c0,c1;
   if(nv) { int sh=4*((k&1)^swap); c0=(a[j*8+k/2]>>sh)&15; c1=(b[j*8+k/2]>>sh)&15; }
   else { c0=a[j*32+k]; c1=b[j*32+k]; }
   double x=nv?lut[c0]:table[c0], y=nv?lut[c1]:table[c1];
   if(!isfinite(x)||!isfinite(y)) return 2;
   v00+=x*x; v11+=y*y; v01+=x*y; nf+=(c0!=c1);
  }
  double base=v00*s0*s0, final=v11*s1*s1, dot=v01*s0*s1;
  double ds=s1-s0; double s2=v00*ds*ds, c2=(v11+v00-2*v01)*s1*s1;
  double cross=2*ds*s1*(v01-v00);
  aa+=base;bb+=final;ab+=dot; dd+=base+final-2*dot;ss+=s2;cc+=c2;cr+=cross;flips+=nf;
 }
 out[0]=aa;out[1]=bb;out[2]=ab;out[3]=dd;out[4]=ss;out[5]=cc;out[6]=cr;out[7]=flips;out[8]=(double)blocks*width;return 0;
}
'''

class File:
    def __init__(self, path):
        self.f = path.open('rb')
        n = struct.unpack('<Q',self.f.read(8))[0]
        if n > 1<<24: raise ValueError('bad safetensors header')
        self.h = json.loads(self.f.read(n)); self.start=8+n
    def read(self,n,off=0,size=None):
        lo,hi=self.h[n]['data_offsets']; size=hi-lo if size is None else size
        if off<0 or size<0 or off+size>hi-lo: raise ValueError('bad read '+n)
        self.f.seek(self.start+lo+off); value=self.f.read(size)
        if len(value)!=size: raise ValueError('short read '+n)
        return value
    def floats(self,n):
        if self.h[n]['dtype']!='F32': raise ValueError('not F32 '+n)
        return np.frombuffer(self.read(n),'<f4').astype(np.float64)

def metrics(rows):
    s=np.sum(np.array(rows,dtype=np.float64),axis=0); a,b,ab,d,sc,co,cross,flips,count=map(float,s)
    c=max(-1.,min(1.,ab/math.sqrt(a*b))); r=math.sqrt(b/a); angle=math.acos(c)
    rad=(r*c-1)**2; ortho=r*r*(1-c*c); energies=np.sort(np.array(rows)[:,3]); n=len(energies)
    return {'relative_frobenius':math.sqrt(max(0,d)/a),'norm_ratio':r,'cosine':c,'angle_degrees':math.degrees(angle),
        'radial_norm_change':r-1,'sin_theta':math.sin(angle), 'radial_projection_delta_energy_fraction':rad/(rad+ortho),
        'orthogonal_delta_energy_fraction':ortho/(rad+ortho), 'code_flip_rate':flips/count,
        'scale_sq_fraction':sc/d,'code_sq_fraction':co/d,'interaction_fraction':cross/d,
        'gini_expert_delta_energy':float(2*np.dot(np.arange(1,n+1),energies)/(n*energies.sum())-(n+1)/n)}

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--layers',default=','.join(map(str,range(24)))); ap.add_argument('--output',default=str(ROOT/'w2b_inkling2_full24.json')); args=ap.parse_args()
    layers=[int(i) for i in args.layers.split(',')]
    if len(set(layers))!=len(layers) or any(i<0 or i>=24 for i in layers): raise ValueError('invalid layers')
    if os.environ.get('CUDA_VISIBLE_DEVICES') != '': raise ValueError('CUDA_VISIBLE_DEVICES must be empty')
    config=json.loads((FINAL.parent/'hf_quant_config.json').read_text()); groups=config['model']['parameter_groups']
    fmt={n:g['compute_dtype'] for g in groups if g['compute_dtype'] in ('nvfp4','mxfp8') for n in g['tensors']}
    if sum(v=='nvfp4' for v in fmt.values())!=40 or sum(v=='mxfp8' for v in fmt.values())!=8: raise ValueError('quant config unexpected')
    a,b=File(BASE),File(FINAL); rows=[]; order_check=None
    with tempfile.TemporaryDirectory(prefix='w2b_cpu_') as tmp:
        src=Path(tmp)/'scan.c'; lib=Path(tmp)/'scan.so'; src.write_text(C)
        subprocess.run(['cc','-O3','-shared','-fPIC',str(src),'-lm','-o',str(lib)],check=True,stdout=subprocess.DEVNULL)
        f=ctypes.CDLL(str(lib)).scan; f.argtypes=[ctypes.c_char_p]*4+[ctypes.c_long,ctypes.c_int,ctypes.c_double,ctypes.c_double,ctypes.c_int,ctypes.POINTER(ctypes.c_double)]; f.restype=ctypes.c_int
        for layer in layers:
            for proj in ('w13','w2'):
                n=f'model.llm.layers.{layer}.mlp.experts.{proj}_weight'; sc=n+'_scale'; nv=fmt[n]=='nvfp4'
                x,y=a.h[n],b.h[n]; es=a.h[sc]['shape']; E,M,K=x['shape']
                if x['shape']!=y['shape'] or E!=128 or es!=[E,M,K//(8 if nv else 32)] or es!=b.h[sc]['shape']: raise ValueError('shape mismatch '+n)
                if x['dtype']!=('U8' if nv else 'F8_E4M3') or y['dtype']!=x['dtype'] or a.h[sc]['dtype']!=('F8_E4M3' if nv else 'U8') or b.h[sc]['dtype']!=a.h[sc]['dtype']: raise ValueError('dtype mismatch '+n)
                if nv:
                    aa=a.floats(n+'_amax'); bb=b.floats(n+'_amax'); da=a.floats(n+'_outer_scale_denominator'); db=b.floats(n+'_outer_scale_denominator')
                    if len(aa)!=E or len(bb)!=E or len(da)!=1 or len(db)!=1 or da[0]<=0 or db[0]<=0 or not np.isfinite(aa).all() or not np.isfinite(bb).all(): raise ValueError('bad global scales')
                    aa/=da[0]; bb/=db[0]
                else: aa=bb=np.ones(E)
                wb=M*K; sb=M*es[-1]; experts=[]
                for e in range(E):
                    raw=[a.read(n,e*wb,wb),b.read(n,e*wb,wb),a.read(sc,e*sb,sb),b.read(sc,e*sb,sb)]
                    result=(ctypes.c_double*9)(); rc=f(*raw,sb,int(nv),aa[e],bb[e],0,result)
                    if rc: raise ValueError(f'decode error {rc} {n} {e}')
                    experts.append(list(result))
                    if layer==0 and proj=='w13' and e==0:
                        other=(ctypes.c_double*9)(); rc=f(*raw,sb,1,aa[e],bb[e],1,other)
                        if rc: raise ValueError('swapped decode error')
                        order_check={'expert':0,'low_first':list(result),'high_first':list(other),'note':'swapping both checkpoints is a common permutation; agreement cannot validate layout'}
                rows.append({'layer':layer,'projection':proj,'format':fmt[n], 'name':n,'metrics':metrics(experts),'expert_sums':experts})
                print(f'{layer} {proj} completed',flush=True)
    out={'method':'float64 reductions over all stored codes; MX row-32 interpretation provisional','base':str(BASE),'final':str(FINAL),'layers':layers,'nibble_order_check':order_check,'rows':rows}
    Path(args.output).write_text(json.dumps(out,sort_keys=True,allow_nan=False,indent=2)+'\n')
if __name__=='__main__': main()

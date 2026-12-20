#!/usr/bin/env python3
"""Stream Inkling expert weights; run --check for deterministic decoding checks.

NVFP4 convention follows checkpoint hf_quant_config.json (amax_denominator,
1x16) and scratch/track2b_v2/converged_v2_packer.py. Accumulations are
float64, not symbolic exact arithmetic. MXFP8 follows per-row 32 weight blocks.
"""
import argparse
import json
import math
import re
import struct
import time
from pathlib import Path
import numpy as np
import torch

ROOT = Path(__file__).resolve().parent
HUB = Path.home() / '.cache/huggingface/hub'
BASE = HUB/'models--thinkingmachines--Inkling-2-Mini-Base/snapshots/b733a3f3232b24bf3f8015d80ca16705d972d40a/model-00001-of-00001.safetensors'
FINAL = HUB/'models--thinkingmachines--Inkling-2-Mini/snapshots/c9d028302cd0f035fdf8e7e91f089a4ce94d2195/model-00001-of-00001.safetensors'
LUT = np.array([0,.5,1,1.5,2,3,4,6,0,-.5,-1,-1.5,-2,-3,-4,-6], dtype=np.float64)
F8 = torch.arange(256, dtype=torch.uint8).view(torch.float8_e4m3fn).float().numpy().astype(np.float64)

class File:
    def __init__(self, path):
        self.f = path.open('rb')
        raw = self.f.read(8)
        if len(raw) != 8: raise ValueError('bad header')
        n = struct.unpack('<Q',raw)[0]
        if n > 1 << 24: raise ValueError('header too large')
        self.h = json.loads(self.f.read(n)); self.h.pop('__metadata__', None)
        self.start = 8+n
    def read(self, name, offset=0, size=None):
        x = self.h[name]; lo,hi = x['data_offsets']
        if size is None: size=hi-lo
        if offset < 0 or offset+size > hi-lo: raise ValueError('invalid read '+name)
        self.f.seek(self.start+lo+offset); b=self.f.read(size)
        if len(b)!=size: raise ValueError('short read '+name)
        return b
    def f32(self, name):
        if self.h[name]['dtype'] != 'F32': raise ValueError('expected F32 '+name)
        return np.frombuffer(self.read(name),dtype='<f4').astype(np.float64)

def nv(raw, scale, multiplier):
    b=np.frombuffer(raw,dtype=np.uint8).reshape(-1,8)
    s=F8[np.frombuffer(scale,dtype=np.uint8)] * multiplier
    if len(s)!=len(b) or not np.isfinite(s).all(): raise ValueError('invalid NV scale')
    q=np.empty((len(b),16), dtype=np.uint8)
    q[:,0::2]=b&15; q[:,1::2]=b>>4
    return q, LUT[q], s[:,None]

def mx(raw,scale):
    q=np.frombuffer(raw,dtype=np.uint8).reshape(-1,32)
    s=np.frombuffer(scale,dtype=np.uint8)
    if len(q)!=len(s) or np.any(s==255): raise ValueError('invalid MX scale')
    v=F8[q]; sc=np.exp2(s.astype(np.float64)-127)[:,None]
    if not np.isfinite(v).all(): raise ValueError('nonfinite FP8')
    return q,v,sc

def sums(q0,v0,s0,q1,v1,s1):
    # delta = v0*(s1-s0) + (v1-v0)*s1. Terms include a cross term.
    a=v0*s0; b=v1*s1; ds=v0*(s1-s0); dm=(v1-v0)*s1; d=b-a
    dot=lambda x,y: float(np.einsum('ij,ij->',x,y,optimize=False))
    return [dot(a,a),dot(b,b),dot(a,b),dot(d,d),dot(ds,ds),dot(dm,dm),2*dot(ds,dm),int(np.count_nonzero(q0!=q1)),int(q0.size)]

def check():
    q,v,s=nv(bytes([0x21,0x87,0x43,0x65,0x09,0xab,0xcd,0xef]),bytes([0x38]),2)
    want=np.array([.5,1,6,0,1.5,2,3,4,-.5,0,-1.5,-1,-3,-2,-6,-4])
    if not np.array_equal(v[0],want) or s[0,0]!=2: raise ValueError('NV test failure')
    result=sums(q,v,s,q,v,s*2)
    if result[3]!=result[4] or result[5]!=0 or result[7]!=0: raise ValueError('decomposition test failure')
    _,x,z=mx(bytes([0x38]*32),bytes([128]))
    if not np.all(x*z==2): raise ValueError('MX test failure')
    print(json.dumps({'check':'pass','nibble_order':'low-high','nv_base_sq':result[0],'nv_delta_sq':result[3],'flip_count':result[7],'mx_value':float((x*z)[0,0])},sort_keys=True))

def summary():
    src=json.loads((ROOT/'w2a_expert_analysis.json').read_text())
    if not src['complete']: raise ValueError('expert analysis incomplete')
    def aggregate(rows):
        values=np.array([e for row in rows for e in row['experts']],dtype=np.float64)
        total=values.sum(axis=0); aa,bb,ab,dd,ss,mm,cross,flips,codes=total
        energy=values[:,3]; energy=np.sort(energy); n=len(energy); es=energy.sum()
        return {'experts':n,'base_sq':aa,'delta_sq':dd,'relative_frobenius':math.sqrt(dd/aa),'cosine':ab/math.sqrt(aa*bb),
                'scale_sq_over_delta_sq':ss/dd,'code_sq_over_delta_sq':mm/dd,'cross_over_delta_sq':cross/dd,
                'code_flip_rate':flips/codes,'code_kind':rows[0]['format'] if len(set(r['format'] for r in rows))==1 else 'mixed NV nibbles and MX bytes',
                'gini_delta_energy':float((2*np.dot(np.arange(1,n+1),energy)/(n*es))-(n+1)/n),
                'top_10pct_delta_energy_share':float(energy[-math.ceil(n*.1):].sum()/es)}
    rows=src['rows']; groups={}
    for region in ('pre','core','post'):
        for projection in ('gate_up','down','all'):
            rr=[r for r in rows if r['region']==region and (projection=='all' or r['projection']==projection)]
            groups[region+'_'+projection]=aggregate(rr)
    for fmt in ('nvfp4','mxfp8'):
        groups[fmt]=aggregate([r for r in rows if r['format']==fmt])
    groups['all']=aggregate(rows)
    groups['per_layer_projection']={str(r['layer'])+'_'+r['projection']:aggregate([r]) for r in rows}
    print(json.dumps(groups,sort_keys=True,allow_nan=False))

def spectra():
    """Full singular values; empirical entry-shuffle null for top-1 energy."""
    a=File(BASE); b=File(FINAL)
    prior=json.loads((ROOT/'inkling2_1244_analysis.json').read_text())
    rows=sorted((r for r in prior['rows'] if r['dtype']=='BF16' and r['relative'] is not None),key=lambda r:-r['relative'])[:10]
    names=[r['name'] for r in rows]+['model.llm.attn_res.attn_queries.5']
    rng=np.random.default_rng(207); out=[]; count=9
    for n in names:
        h=a.h[n]; shape=h['shape']
        if h['dtype']=='BF16':
            def read(f):
                t=np.frombuffer(f.read(n),dtype='<u2').astype(np.uint32)
                return (t<<16).view(np.float32).astype(np.float64).reshape(shape)
        elif h['dtype']=='F32':
            def read(f): return np.frombuffer(f.read(n),dtype='<f4').astype(np.float64).reshape(shape)
        else: raise ValueError('unexpected spectral dtype')
        x=read(a); y=read(b); d=y-x
        norm=float(np.linalg.norm(x)); yn=float(np.linalg.norm(y)); dot=float(np.sum(x*y)); delta=float(np.linalg.norm(d))
        item={'name':n,'shape':shape,'dtype':h['dtype'],'relative':delta/norm,'cosine':dot/(norm*yn),'radial_coefficient':float(np.sum(x*d))/(norm*norm)}
        if d.ndim==2:
            def spec(z):
                sv=np.linalg.svd(z,compute_uv=False); energy=sv*sv; p=energy/energy.sum(); nz=p[p>0]
                return {'top1':float(p[0]),'top8':float(p[:8].sum()),'top32':float(p[:32].sum()),'effective_rank_energy':float(np.exp(-np.sum(nz*np.log(nz)))),'singular_values':sv.tolist()}
            item['base_spectrum']=spec(x); item['final_spectrum']=spec(y); item['delta_spectrum']=spec(d)
            null=[]
            for _ in range(count):
                shuffled=rng.permutation(d.ravel()).reshape(shape)
                null.append(spec(shuffled)['top1'])
            item['permutation_top1']=null; item['permutation_p_one_sided']=(1+sum(z>=item['delta_spectrum']['top1'] for z in null))/(count+1)
        else: item['spectral_note']='F32 vector; angular and radial metrics only; no matrix SVD or matrix shuffle null.'
        out.append(item)
        path=ROOT/'w2a_spectral_analysis.json'; tmp=path.with_suffix('.tmp'); tmp.write_text(json.dumps({'seed':207,'permutations':count,'complete':len(out)==len(names),'rows':out},allow_nan=False,indent=2)+'\n'); tmp.replace(path)
        print('spectral',n,flush=True)

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--check',action='store_true'); ap.add_argument('--spectral',action='store_true'); ap.add_argument('--summary',action='store_true'); ap.add_argument('--limit',type=int,default=0); args=ap.parse_args()
    if args.check: check(); return
    if args.spectral: spectra(); return
    if args.summary: summary(); return
    start=time.monotonic(); a=File(BASE); b=File(FINAL)
    config=json.loads((FINAL.parent/'hf_quant_config.json').read_text())
    groups=config['model']['parameter_groups']
    nvnames={n for g in groups if g['compute_dtype']=='nvfp4' and g['weight_block_shape']==[1,16] and g['weight_scale_format']=='amax_denominator' for n in g['tensors']}
    mxnames={n for g in groups if g['compute_dtype']=='mxfp8' for n in g['tensors']}
    if len(nvnames)!=40 or len(mxnames)!=8: raise ValueError('unexpected quantization config')
    output=ROOT/'w2a_expert_analysis.json'; rows=[]
    if output.exists():
        old=json.loads(output.read_text())
        if old.get('base')!=str(BASE) or old.get('final')!=str(FINAL): raise ValueError('resume checkpoint mismatch')
        rows=old['rows']
    done={r['name'] for r in rows}; names=sorted(nvnames|mxnames,key=lambda n:(int(re.search(r'layers\.(\d+)',n).group(1)),n))
    for n in names:
        if n in done: continue
        x=a.h[n]; y=b.h[n]; sc=n+'_scale'
        if x['shape']!=y['shape'] or x['dtype']!=y['dtype'] or a.h[sc]['shape']!=b.h[sc]['shape']: raise ValueError('shape mismatch '+n)
        E,M,K=x['shape']; eshape=a.h[sc]['shape']; is_nv=n in nvnames
        if E!=128 or eshape != [E,M,K//(8 if is_nv else 32)]: raise ValueError('invalid shape '+n)
        if x['dtype']!=('U8' if is_nv else 'F8_E4M3') or a.h[sc]['dtype']!=('F8_E4M3' if is_nv else 'U8') or b.h[sc]['dtype']!=a.h[sc]['dtype']: raise ValueError('invalid dtype '+n)
        if is_nv:
            ga=a.f32(n+'_amax'); gb=b.f32(n+'_amax'); da=a.f32(n+'_outer_scale_denominator'); db=b.f32(n+'_outer_scale_denominator')
            if len(ga)!=E or len(gb)!=E or len(da)!=1 or len(db)!=1 or da[0]<=0 or db[0]<=0 or not np.isfinite(ga).all() or not np.isfinite(gb).all(): raise ValueError('bad global scales')
        layer=int(re.search(r'layers\.(\d+)',n).group(1)); region='pre' if layer<6 else 'core' if layer<18 else 'post'
        experts=[]; wb=M*K; sb=M*eshape[-1]
        for e in range(E):
            aa=a.read(n,e*wb,wb); bb=b.read(n,e*wb,wb); sa=a.read(sc,e*sb,sb); ss=b.read(sc,e*sb,sb)
            if is_nv: q0,v0,s0=nv(aa,sa,ga[e]/da[0]); q1,v1,s1=nv(bb,ss,gb[e]/db[0])
            else: q0,v0,s0=mx(aa,sa); q1,v1,s1=mx(bb,ss)
            experts.append(sums(q0,v0,s0,q1,v1,s1))
        row={'name':n,'layer':layer,'region':region,'projection':'gate_up' if 'w13_' in n else 'down','format':'nvfp4' if is_nv else 'mxfp8','experts':experts}
        rows.append(row)
        result={'base':str(BASE),'final':str(FINAL),'rows':rows,'seconds':time.monotonic()-start,'complete':len(rows)==48,'columns':['base_sq','final_sq','dot','delta_sq','scale_sq','code_sq','cross','code_flips','codes']}
        tmp=output.with_suffix('.tmp'); tmp.write_text(json.dumps(result,allow_nan=False,indent=2)+'\n'); tmp.replace(output)
        print(f'{len(rows)}/48 {n} {time.monotonic()-start:.1f}s',flush=True)
        if args.limit and len(rows)>=args.limit: break
if __name__=='__main__': main()

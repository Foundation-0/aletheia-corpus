#!/usr/bin/env python3
"""Offline, bounded-memory stored-tensor comparison. U8 values are packed codes, not weights."""
import collections, itertools, json, math, os, re, struct, time
from pathlib import Path
import numpy as np
import torch

H=Path.home()/'.cache/huggingface/hub'
BASE=H/'models--thinkingmachines--Inkling-2-Mini-Base/snapshots/b733a3f3232b24bf3f8015d80ca16705d972d40a/model-00001-of-00001.safetensors'
POST=H/'models--thinkingmachines--Inkling-2-Mini/snapshots/c9d028302cd0f035fdf8e7e91f089a4ce94d2195/model-00001-of-00001.safetensors'
OUT=Path(__file__).resolve().parent
CHUNK=2*1024*1024

def header(f):
    size=struct.unpack('<Q',f.read(8))[0]
    if size>1<<24: raise ValueError('invalid header')
    h=json.loads(f.read(size)); h.pop('__metadata__',None); start=f.tell(); end=0
    for v in sorted(h.values(),key=lambda x:x['data_offsets']):
        i,j=v['data_offsets']; width={'BF16':2,'F32':4,'F8_E4M3':1,'U8':1}[v['dtype']]
        if i!=end or j-i!=width*math.prod(v['shape']): raise ValueError('bad extent')
        end=j
    if start+end!=os.fstat(f.fileno()).st_size: raise ValueError('bad file size')
    return h,start

def category(n):
    if '.controllers.' in n: return 'controller'
    if '.mlp.gate.' in n: return 'moe_router'
    if '.mlp.experts.' in n: return 'moe_experts'
    if '.attn.' in n and any('.'+s in n for s in ('wq_du','wk_dv','wv_dv','wo_ud')): return 'attention_qkvo'
    if 'embed' in n or 'norm' in n or 'lm_head' in n: return 'embedding_norm_head'
    if '.attn.' in n: return 'attention_other'
    return 'other'

def region(n):
    m=re.search(r'model\.llm\.layers\.(\d+)\.',n)
    if not m: return 'outside_llm_layers'
    i=int(m.group(1)); return 'pre_0_5' if i<6 else ('core_6_17' if i<18 else 'post_18_23')

# PyTorch float8 conversion defines E4M3FN; generate a tiny exact lookup table.
lut=torch.arange(256,dtype=torch.uint8).view(torch.float8_e4m3fn).float().numpy().astype(np.float64)
def decode(b,dtype):
    if dtype=='BF16':
        a=np.frombuffer(b,dtype='<u2').astype(np.uint32); return (a<<16).view(np.float32).astype(np.float64)
    if dtype=='F32': return np.frombuffer(b,dtype='<f4').astype(np.float64)
    if dtype=='F8_E4M3': return lut[np.frombuffer(b,dtype=np.uint8)]
    return np.frombuffer(b,dtype=np.uint8).astype(np.float64)

def main():
    t=time.monotonic(); rows=[]; spectral=[]
    with BASE.open('rb') as a, POST.open('rb') as b:
        h,s=header(a); k,z=header(b)
        if len(h)!=1244 or set(h)!=set(k): raise ValueError('expected 1244 matching names')
        for ix,n in enumerate(sorted(h,key=lambda q:h[q]['data_offsets'][0])):
            v=h[n]; w=k[n]
            if v['dtype']!=w['dtype'] or v['shape']!=w['shape']: raise ValueError('mismatch '+n)
            i,j=v['data_offsets']; a.seek(s+i); b.seek(z+w['data_offsets'][0]); aa=bb=ab=dd=0.; changed=0
            want=(len(v['shape'])==2 and (n=='model.llm.layers.6.mlp.gate.weight' or ('.controllers.' in n and not spectral)))
            pieces=[]
            for p in range(i,j,CHUNK):
                size=min(CHUNK,j-p); x=a.read(size); y=b.read(size)
                if len(x)!=size or len(y)!=size: raise ValueError('short read')
                changed+=int(np.count_nonzero(np.frombuffer(x,dtype=np.uint8)!=np.frombuffer(y,dtype=np.uint8)))
                u=decode(x,v['dtype']); q=decode(y,v['dtype']); d=q-u
                if not np.isfinite(u).all() or not np.isfinite(q).all(): raise ValueError('nonfinite '+n)
                aa+=float(np.dot(u,u)); bb+=float(np.dot(q,q)); ab+=float(np.dot(u,q)); dd+=float(np.dot(d,d))
                if want: pieces.append(d)
            row=dict(name=n,shape=v['shape'],dtype=v['dtype'],category=category(n),region=region(n),base_sq=aa,post_sq=bb,delta_sq=dd,relative=math.sqrt(dd/aa) if aa else None,cosine=ab/math.sqrt(aa*bb) if aa and bb else None,changed_bytes=changed,bytes=j-i)
            rows.append(row)
            if want:
                matrix=np.concatenate(pieces).reshape(v['shape']); sv=np.linalg.svd(matrix,compute_uv=False); e=sv*sv; tot=float(e.sum()); prob=e[e>0]/tot if tot else []
                spectral.append(dict(name=n,shape=v['shape'],top1=float(e[:1].sum()/tot) if tot else None,top8=float(e[:8].sum()/tot) if tot else None,top32=float(e[:32].sum()/tot) if tot else None,effective_rank=float(np.exp(-np.sum(prob*np.log(prob)))) if tot else None))
            if (ix+1)%100==0: print(f'{ix+1}/1244 {time.monotonic()-t:.1f}s',flush=True)
    result=dict(base=str(BASE),post=str(POST),count=len(rows),seconds=time.monotonic()-t,spectral=spectral,rows=rows,warning='U8 are NVFP4 packed codes, not numerical weights. F8 are block scales; no cross-dtype physical-weight aggregate is valid.')
    (OUT/'inkling2_1244_analysis.json').write_text(json.dumps(result,allow_nan=False,indent=2)+'\n')
    print('done',result['count'],result['seconds'],flush=True)
if __name__=='__main__': main()

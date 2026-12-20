#!/usr/bin/env python3
"""Full singular spectra for four requested BF16 matrices and vector geometry."""
import json
import sys
from pathlib import Path
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent))
from decode_inkling2_full24 import File, BASE, FINAL

a,b=File(BASE),File(FINAL)
names=['model.llm.layers.6.controllers.k.forget_weight','model.llm.layers.5.attn.wr_du.weight','model.llm.attn_res.attn_queries.5','model.llm.layers.6.attn.wr_du.weight','model.llm.layers.8.controllers.k.forget_weight']
out=[]
for n in names:
    h=a.h[n]; shape=h['shape']; dtype=h['dtype']
    def read(f):
        raw=f.read(n)
        if dtype=='BF16': return (np.frombuffer(raw,dtype='<u2').astype(np.uint32)<<16).view(np.float32).astype(np.float64).reshape(shape)
        if dtype=='F32': return np.frombuffer(raw,dtype='<f4').astype(np.float64).reshape(shape)
        raise ValueError('unexpected dtype')
    x=read(a); y=read(b); d=y-x
    row={'name':n,'shape':shape,'dtype':dtype,'relative':float(np.linalg.norm(d)/np.linalg.norm(x)),'cosine':float(np.sum(x*y)/(np.linalg.norm(x)*np.linalg.norm(y)))}
    if d.ndim==2:
        sv=np.linalg.svd(d,compute_uv=False); ev=sv**2; p=ev/ev.sum(); p=p[p>0]
        row.update({'top1_energy':float(p[0]),'top8_energy':float(p[:8].sum()),'top32_energy':float(p[:32].sum()),'effective_rank_energy':float(np.exp(-np.sum(p*np.log(p)))),'participation_ratio':float(1/np.sum(p*p))})
    else: row['note']='F32 vector; SVD of arbitrary reshape would not be intrinsic'
    out.append(row); print(n,flush=True)
Path(sys.argv[1]).write_text(json.dumps(out,indent=2,sort_keys=True,allow_nan=False)+'\n')

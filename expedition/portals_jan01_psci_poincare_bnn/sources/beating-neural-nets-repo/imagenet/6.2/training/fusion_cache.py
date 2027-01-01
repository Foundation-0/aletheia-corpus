"""Write restartable, per-family feature caches for a fixed multiview recipe."""
import argparse
from functools import partial
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

import numpy as np
from dataio import rgb
from extract import subset

ROOT=Path('fusion_cache')
DIMS={'shape':36864,'color':24576,'region':49152,'opponent':49536,'opregion':49152}


def signature(recipe):
    files=['pixels.py','views.py','local_features.py','encoding.py','fast_geometry.py','packing.py',
           'adaptive_cache.py','fusion_features.py','shape.npz','color.npz','region.npz']
    if set(recipe['streams'])&{'opponent','opregion'}:
        files+=['opponent.py','opponent.npz','opregion.npz']
    out={}
    for file in files:
        with open(Path('choice')/file,'rb') as f:
            out[file]=hashlib.file_digest(f,'sha256').hexdigest()
    return out


def paths(part,rank,kind):
    return ROOT/f'{part}.{rank}.{kind}.npy',ROOT/f'{part}.{rank}.{kind}.json'


def row_bytes(kind,bits):
    d=DIMS[kind]
    return d*3//4 if bits==6 else d//2+d//128*2


def function_id(recipe,kind,files):
    keys=['pixels.py','views.py','local_features.py','encoding.py','fast_geometry.py','packing.py',
          'adaptive_cache.py','fusion_features.py','shape.npz','color.npz','region.npz']
    if kind in ['opponent','opregion']:
        keys+=['opponent.py','opponent.npz','opregion.npz']
    return {k:files[k] for k in keys}


def record(recipe,kind,rows,files):
    return dict(n=len(rows),rows_sha256=hashlib.sha256(rows.astype(np.int64,copy=False).tobytes()).hexdigest(),
                files=function_id(recipe,kind,files),dim=DIMS[kind],bits=recipe['bits'][kind],
                views=recipe['views'],resolutions=recipe['resolutions'],view_weights=recipe['view_weights'])


def decode(rows,recipe):
    from choice.fusion_features import render
    out=[]
    for row in rows:
        b,views=render(rgb(row),recipe)
        out.append((b,int(row),views))
    return out


def stack(items):
    return tuple(np.stack(v) for v in zip(*items))


def worker(a):
    import torch
    from choice.fusion_features import FusionEncoder
    from choice.packing import pack as six
    from choice.adaptive_cache import pack as four
    from image_batches import batches
    torch.set_num_threads(1)
    torch.set_float32_matmul_precision('high')
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    recipe=json.loads(Path(a.recipe).read_text())
    if a.streams: recipe['streams']=a.streams
    rows=np.array_split(subset(a.part),2)[a.rank]
    files=signature(recipe)
    ROOT.mkdir(exist_ok=True)
    outputs={}
    metadata={}
    for kind in recipe['streams']:
        f,m=paths(a.part,a.rank,kind)
        rec=record(recipe,kind,rows,files)
        shape=(len(rows),row_bytes(kind,rec['bits']))
        if f.is_file() and m.is_file() and json.loads(m.read_text())==rec:
            assert np.load(f,mmap_mode='r').shape==shape
            continue
        outputs[kind]=np.lib.format.open_memmap(str(f)+'.tmp',mode='w+',dtype=np.uint8,shape=shape)
        metadata[kind]=rec
    if not outputs:
        print('reused fusion cache',a.part,a.rank)
        return
    recipe=dict(recipe,streams=list(outputs))
    enc=FusionEncoder('choice',recipe)
    seen=np.zeros(len(rows),bool)
    t=time.monotonic()
    n=0
    for _,ids,vs in batches(rows,a.batch,a.workers,partial(decode,recipe=recipe),stack):
        values=enc.values([torch.from_numpy(v).cuda() for v in vs])
        pos=np.searchsorted(rows,ids)
        assert np.array_equal(rows[pos],ids) and not seen[pos].any()
        for kind,v in zip(recipe['streams'],values):
            if n==0:
                assert v.shape==(len(ids),DIMS[kind]) and torch.isfinite(v).all(),(kind,v.shape)
            q=six(v) if recipe['bits'][kind]==6 else four(v)
            outputs[kind][pos]=q.cpu().numpy()
        seen[pos]=True
        n+=len(ids)
        if n//25000!=(n-len(ids))//25000:
            print('fused',a.part,a.rank,n,round(time.monotonic()-t,2))
    assert seen.all()
    for kind,out in outputs.items():
        out.flush()
        f,m=paths(a.part,a.rank,kind)
        os.replace(str(f)+'.tmp',f)
        m.write_text(json.dumps(metadata[kind],indent=2)+'\n')
    print('fused complete',a.part,a.rank,n,round(time.monotonic()-t,2))


def main():
    p=argparse.ArgumentParser()
    p.add_argument('part',choices=['fit','dev','extra'])
    p.add_argument('--recipe',default='fusion_recipe.json')
    p.add_argument('--streams',nargs='+')
    p.add_argument('--rank',type=int,default=-1)
    p.add_argument('--batch',type=int,default=16)
    p.add_argument('--workers',type=int,default=25)
    a=p.parse_args()
    if a.rank>=0:
        import torch
        with torch.inference_mode(): worker(a)
        return
    cards=os.environ['CUDA_VISIBLE_DEVICES'].split(',')
    ps=[subprocess.Popen([sys.executable,'-B',__file__,*sys.argv[1:],'--rank',str(j)],
        env=dict(os.environ,CUDA_VISIBLE_DEVICES=c)) for j,c in enumerate(cards)]
    if any([p.wait() for p in ps]): raise SystemExit('fusion extraction failed')


if __name__=='__main__': main()

"""Cache fixed global spatial descriptors on addressed RGB images."""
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
from extract import subset
from fusion_cache import decode,stack
from image_batches import batches

ROOT=Path('spatial_cache')


def paths(part,rank):
    return ROOT/f'{part}.{rank}.npy',ROOT/f'{part}.{rank}.json'


def meta(rows,recipe):
    names=['spatial.py','adaptive_cache.py','views.py','pixels.py','fusion_features.py']
    return dict(rows=hashlib.sha256(rows.tobytes()).hexdigest(),n=len(rows),
                files={f:hashlib.file_digest(open(Path('choice')/f,'rb'),'sha256').hexdigest() for f in names},
                views=recipe['views'],resolutions=recipe['resolutions'],view_weights=recipe['view_weights'])


def read(parts):
    import torch
    from choice.adaptive_cache import unpack
    from choice.spatial import DIM
    out=[]
    for part in parts:
        for rank in [0,1]:
            f,_=paths(part,rank)
            q=np.load(f,mmap_mode='r')
            for lo in range(0,len(q),4096):
                out.append(unpack(torch.from_numpy(np.array(q[lo:lo+4096])).cuda(),DIM))
    return torch.cat(out)


def worker(a):
    import torch
    from choice.adaptive_cache import pack
    from choice.spatial import Descriptor,DIM
    torch.set_num_threads(1)
    recipe=json.loads(Path(a.recipe).read_text())
    rows=np.array_split(subset(a.part),2)[a.rank]
    out,meta_file=paths(a.part,a.rank)
    rec=meta(rows,recipe)
    shape=(len(rows),DIM//2+DIM//128*2)
    if meta_file.is_file() and out.is_file() and json.loads(meta_file.read_text())==rec:
        assert np.load(out,mmap_mode='r').shape==shape
        print('reuse global spatial',a.part,a.rank)
        return
    ROOT.mkdir(exist_ok=True)
    z=np.lib.format.open_memmap(str(out)+'.tmp',mode='w+',dtype='uint8',shape=shape)
    seen=np.zeros(len(rows),bool)
    enc=Descriptor('cuda')
    start=time.monotonic()
    n=0
    for _,rs,vs in batches(rows,32,25,partial(decode,recipe=recipe),stack):
        idx=np.searchsorted(rows,rs)
        assert np.array_equal(rows[idx],rs) and not seen[idx].any()
        h=enc.values([torch.from_numpy(v).cuda() for v in vs],recipe['view_weights'])[0]
        z[idx]=pack(h).cpu().numpy()
        seen[idx]=True
        n+=len(idx)
        if n//100000!=(n-len(idx))//100000: print('global spatial',a.rank,n,round(time.monotonic()-start,2))
    assert seen.all()
    z.flush()
    del z
    os.replace(str(out)+'.tmp',out)
    meta_file.write_text(json.dumps(rec,indent=2)+'\n')


def main():
    p=argparse.ArgumentParser()
    p.add_argument('part',choices=['fit','dev','extra'])
    p.add_argument('--recipe',default='fusion_recipe.json')
    p.add_argument('--rank',type=int,default=-1)
    a=p.parse_args()
    if a.rank>=0:
        import torch
        with torch.inference_mode(): worker(a)
        return
    cards=os.environ['CUDA_VISIBLE_DEVICES'].split(',')
    ps=[subprocess.Popen([sys.executable,'-B',__file__,*sys.argv[1:],'--rank',str(j)],
        env=dict(os.environ,CUDA_VISIBLE_DEVICES=c)) for j,c in enumerate(cards)]
    assert not any([v.wait() for v in ps])


if __name__=='__main__': main()

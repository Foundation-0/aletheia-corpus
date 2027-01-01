"""Extract a partition into address-aligned caches on both allocated GPUs."""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path

import numpy as np
from dataio import index

CACHE = Path('cache')
KINDS = ['shape','color','region']


def feature_id(directory='choice'):
    p = Path(directory)
    files = ['pixels.py','local_features.py','encoding.py','packing.py'] + [k+'.npz' for k in KINDS]
    return {f:hashlib.file_digest(open(p/f,'rb'),'sha256').hexdigest() for f in files}


def subset(part):
    rows = np.sort(index()[part].astype('int64'))
    assert len(np.unique(rows))==len(rows)
    return rows


def paths(part,rank):
    base = CACHE/f'{part}.{rank}'
    return [Path(str(base)+suffix) for suffix in ('.npy','.json')]


def worker(a):
    import torch
    from choice.encoding import Encoder
    from choice.packing import pack
    from image_batches import batches
    torch.set_num_threads(1)
    torch.manual_seed(0)
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction = False
    rows = np.array_split(subset(a.part),2)[a.rank]
    f,meta = paths(a.part,a.rank)
    record = dict(n=len(rows), rows_sha256=hashlib.sha256(rows.tobytes()).hexdigest(), files=feature_id())
    enc = Encoder('choice')
    dims = [(2*m.d+16)*m.k for m in enc.words+[enc.region]]
    record['dims'] = dims
    shape = (len(rows),sum(dims)*3//4)
    if f.exists() and meta.exists() and record==json.loads(meta.read_text()):
        assert np.load(f,mmap_mode='r').shape==shape
        print('reusing completed cache',a.part,a.rank)
        return
    CACHE.mkdir(exist_ok=True)
    tmp = str(f)+'.tmp'
    out = np.lib.format.open_memmap(tmp,mode='w+',shape=shape,dtype=np.uint8)
    seen = np.zeros(len(rows),dtype=bool)
    start = time.monotonic()
    n = 0
    gen = batches(rows,a.batch,a.workers)
    # Start the Pillow worker pool before initializing any CUDA kernels used in extraction.
    with torch.inference_mode():
        for b,ids,pics in gen:
            pos = np.searchsorted(rows,ids)
            assert np.all(rows[pos]==ids) and not seen[pos].any()
            features = enc.features(torch.from_numpy(pics).cuda())
            x = torch.cat(features,1).contiguous()
            if n==0:
                assert torch.isfinite(x).all() and x.shape== (len(ids),sum(dims))
                print('features',dims, 'shape',pics.shape,'device',torch.cuda.get_device_name())
            out[pos] = pack(x).cpu().numpy()
            seen[pos] = True
            n += len(ids)
            if n//25000 != (n-len(ids))//25000:
                print(a.part,a.rank,n, round(time.monotonic()-start,2),flush=True)
    assert seen.all()
    out.flush()
    del out
    os.replace(tmp,f)
    meta.write_text(json.dumps(record,indent=2)+'\n')
    print('extracted',a.part,a.rank,n,time.monotonic()-start)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('part',choices=['fit','dev','extra'])
    p.add_argument('--rank',type=int,default=-1)
    p.add_argument('--batch',type=int,default=20)
    p.add_argument('--workers',type=int,default=25)
    a = p.parse_args()
    if a.rank>=0:
        worker(a)
        return
    cards = os.environ['CUDA_VISIBLE_DEVICES'].split(',')
    assert len(cards)==2
    ps = [subprocess.Popen([sys.executable,'-B',__file__,*sys.argv[1:],'--rank',str(j)],
          env=dict(os.environ,CUDA_VISIBLE_DEVICES=c)) for j,c in enumerate(cards)]
    codes = [p.wait() for p in ps]
    if any(codes):
        raise SystemExit(f'feature extraction failed {codes}')


if __name__=='__main__':
    main()

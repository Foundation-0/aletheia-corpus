"""Check final fit coverage and the packaged single-image interface at handoff."""
import argparse
import importlib.util
import json
import os
from pathlib import Path

import numpy as np
from dataio import index,rgb


def verify(directory,solution,labels):
    ix=index()
    train=np.concatenate([ix[p] for p in ['fit','dev','extra']]).astype(np.int64)
    assert [len(ix[p]) for p in ['fit','dev','extra']]==[1245167,16000,20000]
    assert len(train)==len(ix['y'])==len(ix['end'])==1281167
    assert np.array_equal(np.sort(train),np.arange(len(train)))
    counts=np.bincount(ix['y'][train],minlength=1000)
    assert counts.shape==(1000,) and np.all(counts>0)
    with np.load(solution) as z:
        assert np.array_equal(z['counts'],counts)
    seen=np.load(labels,mmap_mode='r')
    ordered=np.concatenate([np.sort(ix[p]) for p in ['fit','dev','extra']])
    assert np.array_equal(seen,ix['y'][ordered])
    assert np.array_equal(np.bincount(seen,minlength=1000),counts)
    path=Path(directory).resolve()
    files=list(path.iterdir())
    assert all(p.is_file() and not p.is_symlink() for p in files)
    spec=importlib.util.spec_from_file_location('_verify_final',path/'model.py')
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    f=mod.load(str(path))
    result=f(rgb(int(ix['fit'][0])))
    assert len(set(result))==len(result)==5 and all(type(i) is int and 0<=i<1000 for i in result)
    src=sum(p.stat().st_size for p in files if p.suffix=='.py')
    non=sum(p.stat().st_size for p in files if p.suffix!='.py')
    total=max(non,int(f.resident_bytes))+src+65536
    assert total<=64*1024**2,total
    print('refit verified',len(train),total)
    return dict(n=len(train),counts=counts.tolist(),seed=0)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('directory')
    p.add_argument('solution')
    p.add_argument('labels')
    p.add_argument('out')
    a=p.parse_args()
    info=verify(a.directory,a.solution,a.labels)
    target=Path(a.out)
    tmp=target.with_suffix('.tmp')
    tmp.write_text(json.dumps(info,separators=(',',':'))+'\n')
    os.replace(tmp,target)

"""Recheck the saved candidate lists, without writing to the inputs."""
from pathlib import Path
import hashlib, subprocess, sys, csv, numpy as np
from concurrent.futures import ThreadPoolExecutor
root = Path(sys.argv[1])
rows=list(csv.DictReader(open(sys.argv[2]),delimiter='\t'))
assert len(rows)==len({r['job'] for r in rows})==242
def job(r):
    path=root/(r['job']+'.npy')
    X=np.load(path, mmap_mode='r')
    assert X.shape==(int(r['unique']),21) and X.dtype==np.uint16,(path,X.shape,X.dtype)
    want=int(r['passed'])
    proot=Path(str(path)+'.pr')
    if len(X):
        assert X.flags.c_contiguous and proot.stat().st_size==want*42
        with path.open('rb') as handle:
            handle.seek(X.offset)
            assert X.offset + X.nbytes == path.stat().st_size
            cp=subprocess.Popen(['./quick'],stdin=handle,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
            h=hashlib.sha256()
            with proot.open('rb') as prev:
                while True:
                    buf=cp.stdout.read(1<<20)
                    if not buf: break
                    assert prev.read(len(buf))==buf, path
                    h.update(buf)
                assert not prev.read(1)
            assert cp.wait()==0
        d=h.hexdigest()
    else:
        assert not want
        d='-'
    with path.open('rb') as f: digest=hashlib.file_digest(f,'sha256').hexdigest()
    return (r['job'],len(X),want,digest,d)
import os
jobs=sorted(rows,key=lambda r:-int(r['unique']))
def done(r):
    rec=job(r)
    path=Path('checked')/(rec[0]+'.tsv')
    path.write_text('\t'.join(map(str,rec))+'\n')
    print(rec[0],rec[1],rec[2],flush=True)
Path('checked').mkdir(exist_ok=True)
with ThreadPoolExecutor(int(sys.argv[3])) as pool:
    futures=[pool.submit(done,r) for r in jobs]
    for f in futures:f.result()
with open('filter.tsv','w') as out:
    print('job','candidates','kept','sha256-npy','sha256-pr',sep='\t',file=out)
    for rec in rows:out.write((Path('checked')/(rec['job']+'.tsv')).read_text())

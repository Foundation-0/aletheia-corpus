"""Sequential replay by default. Optional command line argument counts independent workers."""
import concurrent.futures, pathlib, subprocess, sys, os
import cover
from pathlib import Path

def compute(item):
    k,args=item
    code=cover.filecode(k,args)
    target=Path('queue')/code
    flag=target.with_suffix('.ok')
    out=Path(code+'.npy')
    if flag.is_file():return
    if not target.with_suffix('.generated').is_file():
        with target.with_suffix('.log').open('w') as log:
            subprocess.run([sys.executable,'sector%d.py'%k]+args,check=True,stdout=log,stderr=subprocess.STDOUT)
        assert out.is_file()
        target.with_suffix('.generated').touch()
    if out.stat().st_size>128:
        with target.with_suffix('.verify').open('w') as log:
            subprocess.run(['bash','followq.sh',str(out)],check=True,stdout=log,stderr=subprocess.STDOUT)
    else:
        import numpy as np
        assert not len(np.load(out))
    flag.touch()
    print('completed',code,flush=True)

if __name__=='__main__':
    Path('queue').mkdir(exist_ok=True)
    jobs=list(cover.runs())
    with concurrent.futures.ThreadPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv)>1 else 1) as pool:
        list(pool.map(compute,jobs))

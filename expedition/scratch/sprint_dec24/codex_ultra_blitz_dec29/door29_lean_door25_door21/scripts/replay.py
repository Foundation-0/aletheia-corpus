#!/usr/bin/env python3
"""Run in the Lake project directory, on individually named modules or the whole build."""
if not __debug__:
    raise RuntimeError('Verification requires Python assertions to be enabled')
from pathlib import Path
import os, subprocess as sp, sys, time, hashlib, concurrent.futures
os.environ['CUDA_VISIBLE_DEVICES']=''
os.environ['PATH']='[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.37.1/bin:'+os.environ['PATH']
build=Path('.lake/build/lib/lean')
logs=Path(os.getenv('RECEIPTS','../receipts'))/'replay'
logs.mkdir(parents=True,exist_ok=True)
ols={'.'.join(p.relative_to(build).with_suffix('').parts):p for p in build.rglob('*.olean')}
mods=sys.argv[1:] or sorted(ols)
assert mods
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def replay(m):
    obj=ols[m]
    d=sha(obj)
    start=time.monotonic()
    args=['lake','env','[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker','--fresh','-v',m]
    with open(logs/(m+'.txt'),'w') as f:
        print('$',' '.join(args),file=f,flush=True)
        p=sp.run(args,stdout=f,stderr=sp.STDOUT)
        assert sha(obj)==d
        print('olean SHA256',d,file=f)
        print('elapsed %.1f s'%(time.monotonic()-start),file=f)
        print('exit',p.returncode,file=f)
    print(m,p.returncode,round(time.monotonic()-start,2),flush=True)
    return p.returncode
# The root and the parabolic module both replay the large E8 calculation.
# Stagger those two jobs on machines with limited memory.
codes=[]
if 'Door29' in mods and 'Door29.Parabolic' in mods:
    mods.remove('Door29.Parabolic')
    codes.append(replay('Door29.Parabolic'))
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    codes.extend(pool.map(replay,mods))
sys.exit(int(any(codes)))

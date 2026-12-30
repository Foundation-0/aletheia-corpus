"""Record both scripts in each isolated CPU-only mode. Reject any stderr or stdout variation."""
from pathlib import Path
import sys,os,subprocess,concurrent.futures
os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path.cwd()))
from validation52 import *
def run(name,flags):
    env=dict(os.environ,CUDA_VISIBLE_DEVICES='',LC_ALL='C',HF_HUB_OFFLINE='1',PYTHONDONTWRITEBYTECODE='1')
    if not Path('R4_PARITY.json').is_file():env.update(ASTRA52_BOOTSTRAP='1')
    print(name,flags,flush=True)
    p=subprocess.run([sys.executable,*flags,name],capture_output=True,env=env)
    check(p.returncode==0 and not p.stderr,repr(p.stderr[-2000:]))
    return dict(flags=flags,exit=p.returncode,stderr_bytes=len(p.stderr),stdout=p.stdout.decode(),stdout_sha256=sha(p.stdout))
def record():
    seal()
    results=dict(cuda_visible_devices='',LC_ALL='C',PYTHONDONTWRITEBYTECODE='1',python=sys.version,scripts={})
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        for name in SCRIPTS:
            entries=[pool.submit(run,name,f) for f in FLAGS]
            results['scripts'][name]=[r.result() for r in entries]
    r4_check(results)
    if Path('R4_PARITY.json').exists():equivalent(obj('R4_PARITY.json'),results,'R4 replay')
    else:dump('R4_PARITY.json',results)
    seal()
    print('R4 complete',flush=True)
    return results
if __name__=='__main__':record()

"""Run isolated, CPU-only Python variants and record actual receipts."""
import sys,os,subprocess,concurrent.futures
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path.cwd()))
from validation48 import *
def run(name,flags):
    env=dict(os.environ,CUDA_VISIBLE_DEVICES='',HF_HUB_OFFLINE='1',PYTHONDONTWRITEBYTECODE='1')
    if not Path('R4.json').is_file():env.update(ASTRA48_FIRST_RECORD='1')
    print(name,flags,flush=True)
    p=subprocess.run(['python3',*flags,name],capture_output=True,env=env)
    check(p.returncode==0 and not p.stderr,repr(p.stderr[-1500:]))
    return dict(flags=flags,exit=p.returncode,stderr_bytes=len(p.stderr),stdout=p.stdout.decode(),stdout_sha256=sha(p.stdout))
if __name__=='__main__':
    seal()
    results=dict(cuda_visible_devices='',python=sys.version,scripts={})
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        for name in SCRIPTS:
            entries=[pool.submit(run,name,f) for f in FLAGS]
            results['scripts'][name]=[r.result() for r in entries]
    r4_check(results)
    if Path('R4.json').exists():equivalent(obj('R4.json'),results,'R4 replay')
    else:dump('R4.json',results)
    seal()
    print('R4 complete')

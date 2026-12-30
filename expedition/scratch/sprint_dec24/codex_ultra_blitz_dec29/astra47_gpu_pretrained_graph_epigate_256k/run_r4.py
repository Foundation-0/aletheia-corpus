import sys,os,subprocess
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path.cwd()))
from validation47 import *
if __name__=='__main__':
    env=dict(os.environ,CUDA_VISIBLE_DEVICES='',HF_HUB_OFFLINE='1')
    results=dict(cuda_visible_devices='',python=sys.version,scripts={})
    for name in SCRIPTS:
        entries=[]
        for flags in FLAGS:
            print(name,flags,flush=True)
            p=subprocess.run(['python3',*flags,name],capture_output=True,env=env)
            check(p.returncode==0 and not p.stderr,repr(p.stderr[-1500:]))
            entries.append(dict(flags=flags,exit=p.returncode,stderr_bytes=len(p.stderr),stdout=p.stdout.decode(),stdout_sha256=sha(p.stdout)))
        results['scripts'][name]=entries
    r4_check(results);dump('R4.json',results);seal()

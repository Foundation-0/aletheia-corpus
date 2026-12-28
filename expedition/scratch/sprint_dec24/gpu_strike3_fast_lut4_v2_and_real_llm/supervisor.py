import os, subprocess, sys, time
from pathlib import Path
if os.getenv('ALETHEIA_RESOURCE_GUARD_ACTIVE') != '1':
    raise RuntimeError('guard required')
stage = sys.argv[1]
try:
    subprocess.run([sys.executable,'-I','-B','-u','runner.py',stage],check=True)
finally:
    for _ in range(20):
        value = int(subprocess.check_output(['nvidia-smi','-i','0','--query-gpu=memory.used','--format=csv,noheader,nounits'], timeout=5))
        if value < 50:
            break
        time.sleep(.25)
    print(stage,'nvidia-smi exit MiB',value)
    Path('results',stage+'.exit').write_text(str(value)+'\n')
    if value >= 50:
        raise RuntimeError('exit memory')

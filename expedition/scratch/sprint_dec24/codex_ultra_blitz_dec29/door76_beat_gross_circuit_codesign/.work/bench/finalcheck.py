import runpy, time
from subprocess import CalledProcessError
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
start=time.monotonic()
root=Path('.work').resolve()
part=runpy.run_path('run_r4_all.py')['part']
with ThreadPoolExecutor(max_workers=3) as pool:
 jobs=[pool.submit(part,root,'ben',j) for j in range(3)]
 for job in jobs:
  try:
   job.result()
  except CalledProcessError as e:
   print(e.stdout,e.stderr,flush=True)
   raise
observed={(root/('ben'+str(j))).read_bytes() for j in range(3)}
if len(observed)!=1: raise ValueError(observed)
print(observed,round(time.monotonic()-start,2),flush=True)

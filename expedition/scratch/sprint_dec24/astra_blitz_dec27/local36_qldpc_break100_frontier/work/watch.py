import sys,subprocess,time,resource
p=subprocess.Popen(sys.argv[1:],start_new_session=True)
from pathlib import Path
peak=0
t=time.time()
while p.poll() is None:
 rss=0
 for path in Path('/proc').glob('[0-9]*/stat'):
  try:
   st=path.read_text().rsplit(') ',1)[-1].split()
   if int(st[3])!=p.pid:continue
   rss+=int(st[21])*4
  except (ValueError,FileNotFoundError,ProcessLookupError,PermissionError):pass
 if rss>peak:peak=rss
 if rss>2390000:
  print('memory limit',rss,flush=True)
  import os,signal
  os.killpg(p.pid,signal.SIGTERM)
  break
 time.sleep(.22)
print('wall',round(time.time()-t,1),'peak rss KiB',peak,'max child KiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'rc',p.wait(),flush=True)
sys.exit(p.returncode)

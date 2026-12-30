import resource,subprocess,sys,time,os
from pathlib import Path
s=sys.argv[1]
p=subprocess.Popen(['bash','checks.sh','board',s])
m=0
while p.poll() is None:
 time.sleep(.1)
rss=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
Path('receipts',s,'verify_all.rss_kb').write_text(str(rss)+'\n')
print(s,'max rss KiB',rss,flush=True)

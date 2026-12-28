import os,subprocess,sys,time,resource
t=time.monotonic()
p=subprocess.Popen(sys.argv[1:],start_new_session=True)
hi=0
while p.poll() is None:
 try:
  ps=[p.pid]; rss=0
  for pid in ps:
   try:
    with open(f'/proc/{pid}/statm') as f:rss+=int(f.read().split()[1])*4
    for task in os.listdir(f'/proc/{pid}/task'):
     with open(f'/proc/{pid}/task/{task}/children') as f:ps.extend(map(int,f.read().split()))
   except OSError: pass
  hi=max(hi,rss)
  if hi>1840000:
   print('memory guard',hi,flush=True);os.killpg(p.pid,9);break
 except OSError: pass
 time.sleep(.035)
print('rc',p.wait(),'rss',hi,'elapsed',round(time.monotonic()-t,2),flush=True)
sys.exit(p.returncode)

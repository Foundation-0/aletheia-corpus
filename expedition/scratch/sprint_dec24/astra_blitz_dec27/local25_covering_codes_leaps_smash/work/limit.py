import resource,sys,subprocess,time,os
start=time.monotonic()
p=subprocess.Popen(sys.argv[1:])
peak=0
while p.poll() is None:
 entries={}
 for pid in os.listdir('/proc'):
  if pid.isdecimal():
   try:
    parts=open('/proc/'+pid+'/stat').read().rsplit(')',1)[1].split()
    entries[int(pid)]=(int(parts[1]),int(parts[21]))
   except (OSError,ValueError,IndexError):pass
 family={p.pid}
 while True:
  kids={pid for pid,(parent,_) in entries.items() if parent in family}
  if kids<=family: break
  family.update(kids)
 rss=sum(entries.get(pid,(0,0))[1] for pid in family)*4
 peak=max(peak,rss)
 if rss>1900000:
  for pid in sorted(family,reverse=True):
   try:os.kill(pid,9)
   except ProcessLookupError:pass
 time.sleep(.1)
print(sys.argv[-1],p.returncode,round(time.monotonic()-start,2),'s',peak,'KiB aggregate RSS,',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'KiB max RSS',file=sys.stderr)
sys.exit(p.returncode)

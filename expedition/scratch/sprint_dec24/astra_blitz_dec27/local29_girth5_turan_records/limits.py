import os,sys,time,resource,subprocess
os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[-4:-2] or sorted(os.sched_getaffinity(0))[:2])
t=time.monotonic()
p=subprocess.run(sys.argv[1:])
stat=resource.getrusage(resource.RUSAGE_CHILDREN)
print('rc',p.returncode,'seconds',round(time.monotonic()-t,2),'peak KiB',stat.ru_maxrss,flush=True)
sys.exit(p.returncode)

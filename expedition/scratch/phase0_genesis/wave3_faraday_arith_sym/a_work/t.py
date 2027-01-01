import resource,subprocess,sys,time
resource.setrlimit(resource.RLIMIT_AS,(400*2**20,400*2**20))
t=time.time()
p=subprocess.run(sys.argv[1:])
r=resource.getrusage(resource.RUSAGE_CHILDREN)
s=f'cpu {r.ru_utime+r.ru_stime:.5f} real {time.time()-t:.3f} maxrss {r.ru_maxrss} KiB '+' '.join(sys.argv[1:])
print(s,file=sys.stderr)
with open('a_work/tlog','a') as f:print(s,file=f)
exit(p.returncode)

"""peak.py cmd...: run a command; report exit code, wall and CPU seconds, largest process, and peak memory of the whole cgroup"""
import resource,subprocess,sys,time
t=time.time();r=subprocess.run(sys.argv[1:]).returncode;w=time.time()-t;u=resource.getrusage(resource.RUSAGE_CHILDREN)
def cg(name):
    try: return int(open('/sys/fs/cgroup'+open('/proc/self/cgroup').read().strip().split('::')[1]+'/'+name).read())//1048576
    except (OSError,ValueError,IndexError): return -1
print('rc %d wall %.1fs cpu %.1fs maxrss %d MiB cgroup-peak %d MiB of %d MiB'%(r,w,u.ru_utime+u.ru_stime,u.ru_maxrss//1024,cg('memory.peak'),cg('memory.max')),flush=True);sys.exit(r)

"""Run serially on two logical CPUs and sample the resident set of the process group."""
import os,sys,time,subprocess,resource
os.sched_setaffinity(0,set(sorted(os.sched_getaffinity(0))[:2]))
os.environ.update(LEAN_NUM_THREADS='2',CUDA_VISIBLE_DEVICES='',OMP_NUM_THREADS='2')
start=time.monotonic()
p=subprocess.Popen(sys.argv[1:],start_new_session=True)
peak=0
while p.poll() is None:
 mem=0
 for pid in os.listdir('/proc'):
  if not pid.isdecimal(): continue
  try:
   if os.getpgid(int(pid))==p.pid:
    with open(f'/proc/{pid}/statm') as f:mem+=int(f.read().split()[1])*os.sysconf('SC_PAGE_SIZE')//1024
  except (ProcessLookupError,FileNotFoundError,PermissionError):pass
 peak=max(peak,mem)
 if mem>1980000:os.killpg(p.pid,15)
 time.sleep(0.04)
print(f'RC={p.returncode} elapsed={time.monotonic()-start:.2f}s sampled_group_RSS_KiB={peak} max_child_RSS_KiB={resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}',flush=True)
sys.exit(p.returncode)

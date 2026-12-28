import subprocess,time,resource,sys,os,ctypes
from pathlib import Path
if ctypes.CDLL(None).prctl(41,1,0,0,0): raise ValueError("THP")
os.environ.update(MIMALLOC_PURGE_DELAY="0",MIMALLOC_ALLOW_LARGE_OS_PAGES="0",MIMALLOC_EAGER_COMMIT="0",MIMALLOC_ARENA_EAGER_COMMIT="0")
t=time.monotonic()
p=subprocess.Popen(sys.argv[1:])
mem={}
while p.poll() is None:
    try:
        for l in Path(f'/proc/{p.pid}/smaps_rollup').read_text().splitlines():
            name=l.split(':')[0]
            if name in ['Rss','Pss','Anonymous','Private_Dirty','Pss_Anon','Pss_File','Shared_Clean','Private_Clean']:
                mem[name]=max(mem.get(name,0),int(l.split()[1]))
    except (OSError,ValueError):pass
    time.sleep(0.15)
print(f'{os.path.basename(sys.argv[1])} RC={p.returncode} peak_KiB={resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} elapsed={time.monotonic()-t:.2f} samples_KiB={mem}',flush=True)
sys.exit(p.returncode)

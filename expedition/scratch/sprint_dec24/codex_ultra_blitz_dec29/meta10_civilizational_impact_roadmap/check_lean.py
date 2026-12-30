"""Optional independent, memory-guarded elaboration. No writes to sibling trees."""
import hashlib, os, resource, subprocess, sys
from pathlib import Path
home = Path.home()
here = Path(__file__).resolve().parent
os.chdir(here)
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
os.environ.update(OMP_NUM_THREADS='1', LEAN_NUM_THREADS='1', CUDA_VISIBLE_DEVICES='', TMPDIR=str(here), MALLOC_ARENA_MAX='1')
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
lean = home/'.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean'
retry='--retry' in sys.argv
mem='810' if retry else '460'
guard = ['systemd-run','--user','--quiet','--scope','-p','MemoryMax=890M' if retry else 'MemoryMax=768M','-p','MemorySwapMax=0','-p','CPUQuota=100%','taskset','-c',str(min(os.sched_getaffinity(0))),'timeout','65s',str(lean),'-j1','-M',mem,'-DwarningAsError=true']
folder=here/'lean_checks'
folder.mkdir(exist_ok=True)
if not (folder/'toolchain.txt').exists():
    (folder/'toolchain.txt').write_bytes(subprocess.check_output(guard+['--version']))
for study in sys.argv[1:]:
    base='meta'+study[1:] if study.startswith('M') else 'door'+study
    for p in sorted(Path('..').glob(base+'_*/'+'*.lean')):
        if p.name in ('Probe.lean','Check.lean'):continue
        data=p.read_bytes()
        if [s for s in data.splitlines() if s.startswith(b'import ')] != [b'import Init']: continue
        dest=folder/(p.stem+('_retry' if retry else '')+'.txt')
        digest=hashlib.sha256(data).hexdigest()
        if dest.exists() and digest in dest.read_text():continue
        run=subprocess.run(guard+[str(p)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if p.read_bytes()!=data: raise ValueError(str(p))
        log=f'{digest}  {p}\nLean v4.37.1 -j1 -M {mem} -DwarningAsError=true\nexit={run.returncode}\n'
        dest.write_bytes(log.encode()+run.stdout)
        print(p.name,run.returncode,run.stdout[:120],flush=True)

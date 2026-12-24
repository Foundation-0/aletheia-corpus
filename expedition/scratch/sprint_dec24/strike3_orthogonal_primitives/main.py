from common import *
import bayes,scope,equilibrium,learned,counters,faults,traceback,signal
from pathlib import Path
start=time.monotonic()
assert not cpu and t.cuda.device_count()==1 and t.cuda.get_device_name()=='NVIDIA L4'
setup(17)
audit=json.loads(Path('operator_audit.json').read_text())
assert list(SEEDS)==audit['seeds']
emit('hardware',name=t.cuda.get_device_name(),torch=t.__version__,cuda=t.version.cuda,
     source={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in Path('.').glob('*') if p.is_file()})
def attempt(label,fn,*args):
    try:
        fn(*args)
    except Exception:
        emit('error',stage=label,trace=traceback.format_exc()[-1700:])
    emit('elapsed',stage=label,seconds=round(time.monotonic()-start,3))
def scopes():
    launch=scope.kernels()
    for seed in SEEDS: scope.trial(seed,launch)
def diagnostic():
    emit('trap',**equilibrium.checks())
    emit('faults',caught=faults.tests())
def profile():
    def end(*args): raise TimeoutError('NCU measurement time limit')
    signal.signal(signal.SIGALRM,end)
    signal.alarm(290)
    try: counters.measure()
    except Exception as e: emit('ncu',available=False,reason=str(e)[:500])
    finally: signal.alarm(0)
for stage in sys.argv[1:]:
    if stage=='check': attempt(stage,diagnostic)
    if stage=='A':
        for seed in SEEDS:
            for cuts in (True,False): attempt(stage,bayes.trial,seed,cuts)
    if stage=='B3a': attempt(stage,scopes)
    if stage=='C':
        for seed in SEEDS: attempt(stage,equilibrium.trial,seed)
    if stage=='profile': attempt(stage,profile)
    if stage=='B3b':
        for seed in SEEDS:
            for task in ('s5','dyck','branch'):
                attempt(task,learned.trial,seed,task)
emit('done',peak=t.cuda.max_memory_allocated(),seconds=time.monotonic()-start)

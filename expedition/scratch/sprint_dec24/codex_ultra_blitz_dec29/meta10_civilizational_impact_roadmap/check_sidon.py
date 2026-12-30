"""Re-encode the C11 partition, keeping its relational definitions and theorem."""
from pathlib import Path
import hashlib,os,re,resource,subprocess
home=Path(__file__).resolve().parent
os.chdir(home)
cpu=min(os.sched_getaffinity(0))
os.sched_setaffinity(0,{cpu})
os.environ.update(OMP_NUM_THREADS='1',LEAN_NUM_THREADS='1',CUDA_VISIBLE_DEVICES='',TMPDIR=str(home),MALLOC_ARENA_MAX='1')
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
digest=lambda b:hashlib.sha256(b).hexdigest()
def build(b):
    if digest(b)!='bc3954b29af291c498bfcd17fe9ecb29fb58a66c7bf48e8ff353878fda32ab96':raise ValueError('C11 source')
    classes=[list(map(int,line.split()[1:])) for line in re.findall(r'^\d\d  \d[ \d]*$',b.decode(),re.M)]
    if len(classes)!=13 or sorted(sum(classes,[]))!=list(range(1,180)):raise ValueError('partition')
    code=0
    rows=[]
    for i,C in enumerate(classes):
        table={}
        for x in C:
            code+=i<<(4*x)
            for y in C:
                if x<=y:
                    if x+y in table:raise ValueError('sum collision')
                    table[x+y]=x
        rows.append(sum(a<<(8*z) for z,a in table.items()))
    source='\n'.join(re.findall(r'\x60{3}lean\n(.*?)\x60{3}',b.decode(),re.S))
    front,rest=source.split('def C :',1)
    declarations=rest[rest.index('def upto '):]
    packed='-- C11 L92–104. Four bits per color. Each byte at offset 8*z decodes the smaller summand.\n'
    packed+=f'def col (x : Nat) : Nat := (({code} : Nat) >>> (4*x)) &&& 15\n\n'
    packed+='def row : Nat → Nat\n'+''.join(f'  | {i} => {v}\n' for i,v in enumerate(rows))+'  | _ => 0\n\n'
    packed+='def decode (i z : Nat) : Nat × Nat :=\n  let a := (row i >>> (8*z)) &&& 255\n  (a, z-a)\n\n'
    return (front+packed+declarations).encode()
if __name__=='__main__':
    original=next(home.parent.glob('cloud_c11_*/CLOUD_C11_REPORT.md')).read_bytes()
    lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean'
    src=build(original)
    Path('SR13_checked.lean').write_bytes(src)
    cmd=['systemd-run','--user','--quiet','--scope','-p','MemoryMax=870M','-p','MemorySwapMax=0','-p','CPUQuota=100%','taskset','-c',str(cpu),'timeout','95s',str(lean),'-j1','-DwarningAsError=true','--stdin']
    run=subprocess.run(cmd,input=src,capture_output=True)
    out='Original C11 '+digest(original)+'\nSR13_checked.lean '+digest(src)+'\nLean 4.37.1 -j1 -DwarningAsError=true --stdin exit='+str(run.returncode)+'\n'
    out+=(run.stdout+run.stderr).decode()
    Path('SR13_replay.txt').write_text(out)
    print(out[:650])
    if run.returncode or out.count('does not depend on any axioms')!=2:raise SystemExit(1)

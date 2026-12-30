"""Supplemental replays of hash-pinned reviewed sources. Each compiler has a hard cgroup limit."""
import hashlib, os, re, subprocess, sys, resource
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
cpu=min(os.sched_getaffinity(0))
os.sched_setaffinity(0,{cpu})
os.environ.update(OMP_NUM_THREADS='1',LEAN_NUM_THREADS='1',CUDA_VISIBLE_DEVICES='',TMPDIR=str(Path.cwd()))
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean'
guard=['systemd-run','--user','--quiet','--scope','-p','MemoryMax=870M','-p','MemorySwapMax=0','-p','CPUQuota=100%','taskset','-c',str(cpu),'timeout','100s',str(lean),'-j1','-DwarningAsError=true']
def sha(b):return hashlib.sha256(b).hexdigest()
def pinned(glob,h):
    p=next(Path('..').glob(glob))
    b=p.read_bytes()
    if sha(b)!=h:raise ValueError(p)
    return p,b
if 'U16' in sys.argv:
    p,b=pinned('cloud_u16_*/CLOUD_U16_REPORT.md','5ac05a0aad844983fb87608963707d5ef2af2621a1946beddbb936e3dfc1dc92')
    payload=re.search(rb'\x60{3}python\n(.*?)\x60{3}',b,re.S)[1]
    sections=re.findall(rb'\x60{3}lean\n(.*?)\x60{3}',b,re.S)
    lines=[sha(b)+'  '+str(p),'Python fenced source sha256='+sha(payload)]
    for flags in (['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error']):
        result=subprocess.run([sys.executable,*flags,'-'],input=payload,capture_output=True,check=True)
        if result.stderr or sha(result.stdout)!='44768cb038c57a18ed0a3a7ac6e04089c4acfdf727d247921fe9930752043acb':raise ValueError('stdout')
        lines.append(' '.join(flags)+' exit=0 stdout='+sha(result.stdout))
    lines.append(result.stdout.decode())
    source=b'\n'.join(sections)
    run=subprocess.run(guard+['--stdin'],input=source,capture_output=True)
    lines.append('Lean 4.37.1 -j1 -DwarningAsError=true --stdin sha256='+sha(source)+' exit='+str(run.returncode))
    lines.extend([run.stdout.decode(),run.stderr.decode()])
    Path('U16_replay.txt').write_text('\n'.join(lines))
    print('U16',run.returncode,flush=True)
if 'D72' in sys.argv:
    p,b=pinned('door72_*/FastMatMulCert.lean','3c28a24fc81e4e87c396c44e685bb8c313c6c4cea1111a24813b1469fc88974f')
    run=subprocess.run(guard+[str(p)],capture_output=True)
    log=sha(b)+'  '+str(p)+'\nLean v4.37.1 -j1 -DwarningAsError=true, cgroup MemoryMax=870M\nexit='+str(run.returncode)+'\n'
    Path('lean_checks/FastMatMulCert_zfinal.txt').write_bytes(log.encode()+run.stdout+run.stderr)
    print('D72',run.returncode,flush=True)
if 'M08' in sys.argv:
    import json,runpy
    p,b=pinned('meta08_*/compatibility.py','e8186c6273c6d9a4ad7e6dae1cd297a5ac9d8b297d43111ac8b43fe5b8c7b423')
    checks=json.loads((p.parent/'checks.json').read_bytes())
    patch=runpy.run_path(str(p))
    lines=['Lean 4.37.1 -j1 -DwarningAsError=true --stdin, hard 870M, compatibility.py '+sha(b)]
    for name in ['FastMatMulCert','SubspaceCoveringBounds','RadiiPolynomial','OrthogonalDesigns','TensorLowerBounds','EquiangularFrames','RationalAbsIntSoundness','CoreCertKernel']:
        if name=='CoreCertKernel':
            raw=(p.parent/(name+'.lean')).read_bytes()
            target=checks['core']['compile']['source']
        else:
            m=checks['modules'][name]
            _,raw=pinned('door*/'+name+'.lean',m['original']['sha256'])
            target=m['revised']['sha256']
        fixed=patch['revised'](name,raw.decode()).encode()
        if sha(fixed)!=target:raise ValueError('edited hash '+name)
        run=subprocess.run(guard+['--stdin'],input=fixed,capture_output=True)
        lines.append(name+' '+sha(raw)+' '+target+' exit='+str(run.returncode))
        if run.stdout or run.stderr:lines.append((run.stdout+run.stderr).decode())
        Path('M08_replay.txt').write_text('\n'.join(lines)+'\n')
        print(name,run.returncode,flush=True)
if 'C13' in sys.argv:
    p,b=pinned('cloud_c13_*/CLOUD_C13_REPORT.md','a143a2e2df4123969a93b6e013c0a1047a730b729c10e9fd897a73f5d04c5bec')
    def block(tag):
        return re.search(rb'\x60{3}'+tag+rb'\n(.*?)\x60{3}',b,re.S)[1]
    source=block(b'lean')
    run=subprocess.run(guard+['--stdin'],input=source,capture_output=True)
    if run.returncode or run.stderr or run.stdout.count(b'does not depend on any axioms')!=6:raise ValueError(run)
    lines=[sha(b)+'  '+str(p),'Lean 4.37.1 -j1 -DwarningAsError=true --stdin sha256='+sha(source)+' exit=0',run.stdout.decode()]
    payload=block(b'python')
    lines.append('Python fenced source sha256='+sha(payload))
    def limitpython():
        resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
    for flags in (['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error']):
        result=subprocess.run([sys.executable,*flags,'-'],input=payload,capture_output=True,check=True,timeout=110,preexec_fn=limitpython)
        if result.stderr or result.stdout!=block(b'text'):raise ValueError(result)
        lines.append(' '.join(flags)+' exit=0 stdout='+sha(result.stdout))
        print(lines[-1],flush=True)
    lines.append(result.stdout.decode())
    Path('C13_replay.txt').write_text('\n'.join(lines))
if 'C17' in sys.argv:
    p,b=pinned('cloud_c17_*/CLOUD_C17_REPORT.md','5892072818aeacd0523f858a2e255c7dbfda3e2a3a610ca5444656dacff89214')
    source=re.search(rb'\x60{3}lean\n(.*?)\x60{3}',b,re.S)[1]
    run=subprocess.run(guard+['--stdin'],input=source,capture_output=True)
    lines=[sha(b)+'  '+str(p),'Lean 4.37.1 -j1 -DwarningAsError=true --stdin sha256='+sha(source)+' exit='+str(run.returncode),run.stdout.decode(),run.stderr.decode()]
    Path('C17_replay.txt').write_text('\n'.join(lines))
    print('C17',run.returncode,flush=True)
if 'M06' in sys.argv:
    p,b=pinned('meta06_*/ObstructionInversionTax.lean','338ebbdc6868c766fab764ed491b181d0c9ec3252bf85aab93e6deacdbfe70f5')
    command=[part.replace('870M','930M') for part in guard]
    run=subprocess.run(command+['--stdin'],input=b,capture_output=True)
    log=sha(b)+'  '+str(p)+'\nLean v4.37.1 -j1 -DwarningAsError=true, cgroup MemoryMax=930M\nexit='+str(run.returncode)+'\n'
    Path('lean_checks/ObstructionInversionTax_zfinal.txt').write_bytes(log.encode()+run.stdout+run.stderr)
    print('M06',run.returncode,flush=True)
if 'C11' in sys.argv:
    p,b=pinned('cloud_c11_*/CLOUD_C11_REPORT.md','bc3954b29af291c498bfcd17fe9ecb29fb58a66c7bf48e8ff353878fda32ab96')
    source=b'\n'.join(re.findall(rb'\x60{3}lean\n(.*?)\x60{3}',b,re.S))
    payload=re.search(rb'\x60{3}python\n(.*?)\x60{3}',b,re.S)[1]
    expected=re.search(rb'Verbatim execution output\n\n\x60{3}text\n(.*?)\x60{3}',b,re.S)[1]
    lines=[sha(b)+'  '+str(p),'Python fenced source sha256='+sha(payload)]
    for flags in (['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error']):
        run=subprocess.run([sys.executable,*flags,'-'],input=payload,capture_output=True,check=True)
        if run.stdout!=expected or run.stderr:raise ValueError('C11 execution')
        lines.append(' '.join(flags)+' exit=0 stdout='+sha(run.stdout))
    lines.append(expected.decode())
    command=[part.replace('870M','930M') for part in guard]
    run=subprocess.run(command+['--stdin'],input=source,capture_output=True)
    lines.extend(['Lean 4.37.1 -j1 -DwarningAsError=true --stdin sha256='+sha(source)+' exit='+str(run.returncode),run.stdout.decode(),run.stderr.decode()])
    Path('C11_replay.txt').write_text('\n'.join(lines))
    print('C11',run.returncode,run.stdout[:200],flush=True)

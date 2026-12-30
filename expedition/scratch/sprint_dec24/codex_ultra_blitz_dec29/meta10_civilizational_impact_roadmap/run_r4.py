#!/usr/bin/env python3
"""Run the audit serially in three independent interpreters. Publish receipts on success only."""
import hashlib, os, resource, subprocess, sys
from pathlib import Path
home=Path(__file__).resolve().parent
os.chdir(home)
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
os.environ.update(OMP_NUM_THREADS='1',CUDA_VISIBLE_DEVICES='',TMPDIR=str(home))
if sys.argv[1:] not in ([],['--pinned']):raise SystemExit('use run_r4.py [--pinned]')
log=['META10 inventory R4 | stdlib | one CPU | OMP_NUM_THREADS=1 | CUDA_VISIBLE_DEVICES empty']
common=None
for flags in (['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error']):
    cmd=flags+['verify_portfolio_meta_audit.py']+sys.argv[1:]
    r=subprocess.run([sys.executable]+cmd,capture_output=True)
    if r.returncode or r.stderr:raise SystemExit(r.stderr.decode() or 'audit exited '+str(r.returncode))
    if common is None:common=r.stdout
    if common!=r.stdout:raise SystemExit('parity failure')
    log.append('python3 '+' '.join(cmd)+' exit=0 stderr=empty bytes='+str(len(common))+' sha256='+hashlib.sha256(common).hexdigest())
subprocess.run([sys.executable,'-I','-B','-W','error','assemble_roadmap.py','--check'],check=True)
peak=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
if peak>1048576:raise SystemExit('RSS')
log+=['PASS 3/3 identical bytes. Maximum child RSS KiB '+str(peak),'',common.decode()]
Path('R4.txt').write_text('\n'.join(log))
files=sorted([p for p in home.iterdir() if p.suffix in ('.py','.tsv','.json','.md') and not p.name.startswith('_')]+[home/'R4.txt',home/'U16_replay.txt',home/'M08_replay.txt',home/'C13_replay.txt',home/'C17_replay.txt',home/'C11_replay.txt']+list((home/'lean_checks').glob('*.txt')))
out=[]
for p in files:
    with p.open('rb') as h:
        out.append(hashlib.file_digest(h,'sha256').hexdigest()+'  '+str(p.relative_to(home))+'\n')
Path('SHA256SUMS').write_text(''.join(out))
print('\n'.join(log[:5]))

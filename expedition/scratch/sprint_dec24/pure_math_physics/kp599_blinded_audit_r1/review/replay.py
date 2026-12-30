"""Run a fresh matrix of nine isolated executions. Compare bytes, independently of the manifest."""
import hashlib,json,os,subprocess,sys
from pathlib import Path
root=Path(__file__).resolve().parent
src=root/sys.argv[1]
dest=root/(sys.argv[1]+'_replay')
dest.mkdir(exist_ok=True)
tmp=dest/'scratch'
tmp.mkdir(exist_ok=True)
env=dict(PATH=os.environ['PATH'],TMPDIR=str(tmp),LC_ALL='C')
gold=json.loads((src/'R4.json').read_text())
rows=[]
for file in ['verify_kp599','independent_recheck','mutate_kp599']:
    first=None
    for tag,mode in [('IB','-I -B'),('IOB','-I -O -B'),('IBWerror','-I -B -W error')]:
        log=file+'.'+tag
        result=subprocess.run([sys.executable,*mode.split(),file+'.py'],env=env,cwd=src,capture_output=True,timeout=300)
        for suffix,data in [('.out',result.stdout),('.err',result.stderr)]:
            (dest/(log+suffix)).write_bytes(data)
            if data!=(src/'R4_logs'/(log+suffix)).read_bytes():
                raise RuntimeError('archived output differs',log,suffix)
        if first is None: first=result.stdout
        if result.returncode or result.stderr or not first or result.stdout!=first:
            raise RuntimeError('run failed',log)
        row=dict(script=file+'.py',mode=mode,exit=result.returncode,stderr_bytes=len(result.stderr),
                 stdout_sha256=hashlib.sha256(result.stdout).hexdigest())
        rows.append(row)
        if file=='mutate_kp599' and first.count(b'KILLED   (rc=1)')!=53:
            raise RuntimeError('unexpected mutation record',log)
        print(log,'exit',result.returncode,'stderr',len(result.stderr),'bytes',len(first),row['stdout_sha256'],flush=True)
tmp.rmdir()
if rows!=gold['runs'] or gold['passed']!=9 or gold['total']!=9 or gold['stdout_parity'] is not True:
    raise RuntimeError('receipt mismatch')
print('PASS 9/9, archived bytes and metadata match, version',sys.version.split()[0],'archived',gold['python'])

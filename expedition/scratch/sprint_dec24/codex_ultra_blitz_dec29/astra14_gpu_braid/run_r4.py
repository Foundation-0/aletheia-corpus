"""Repeat the complete CPU audit in three isolated interpreter modes."""
import hashlib, json, os, subprocess, sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from inputs import ROOT,write,filehash

def main():
    os.chdir(ROOT)
    path=ROOT/'r4'
    path.mkdir(exist_ok=True)
    modes=[('normal',['-I','-B']),('optimized',['-I','-O','-B']),('warnings',['-I','-B','-W','error'])]
    outputs=[]
    info=[]
    for name,flags in modes:
        proc=subprocess.run([sys.executable,*flags,'verify_astra14.py'],capture_output=True,check=False,
                            env=dict(os.environ,HF_HUB_OFFLINE='1',PYTHONDONTWRITEBYTECODE='1',TMPDIR=str(ROOT/'.tmp')))
        (path/(name+'.out')).write_bytes(proc.stdout)
        (path/(name+'.err')).write_bytes(proc.stderr)
        if proc.returncode or proc.stderr or not proc.stdout:
            raise SystemExit(name+' verification failed '+proc.stderr.decode(errors='replace'))
        outputs.append(proc.stdout)
        info.append(dict(name=name,flags=flags,returncode=proc.returncode,stderr_bytes=len(proc.stderr),
                         stdout_sha256=hashlib.sha256(proc.stdout).hexdigest(),stdout_bytes=len(proc.stdout)))
    if len(set(outputs))!=1:
        raise SystemExit('R4 stdout mismatch')
    record=json.loads(outputs[0])
    n=len(record['killed'])
    source=sum(name.startswith('source.') for name in record['killed'])
    if record['kill_count']!=n or n<30 or source==0 or source==n:
        raise SystemExit('mutation guard')
    record.update(modes=info,byte_identical=True,mutations=n,killed_count=n,kill_rate=1.0,
                  source_mutations=source,semantic_mutations=n-source,
                  verifier_sha256=filehash('verify_astra14.py'),python=sys.version.split()[0],
                  scope='CPU receipt and gate replay. Each interpreter tests the same invalid values before digest checks, plus mutated source buffers against sealed hashes. No GPU retraining.')
    write('R4.json',record)
    print('3/3 identical',info[0]['stdout_sha256'],str(n)+'/'+str(n),'mutations rejected')

if __name__=='__main__':
    main()

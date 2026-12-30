"""Build from raw evidence. Run parity once to capture and again on the sealed publication."""
import sys,subprocess,concurrent.futures
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from release54 import *
from figure54 import figure
def run(name,flags,capture):
    env=dict(os.environ,**ENV,HF_HUB_OFFLINE='1')
    if capture:env['ASTRA54_CAPTURE']='1'
    else:env.pop('ASTRA54_CAPTURE',None)
    p=subprocess.run([sys.executable,*flags,name],capture_output=True,env=env)
    check(p.returncode==0 and not p.stderr,repr(p.stderr[-2500:]))
    return dict(flags=flags,exit=p.returncode,stderr_bytes=len(p.stderr),stdout=p.stdout.decode(),stdout_sha256=sha(p.stdout))
def parity_runs(capture):
    d=dict(environment=ENV,python=sys.version,scripts={})
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        for name in SCRIPTS:
            jobs=[pool.submit(run,name,flags,capture) for flags in FLAGS]
            results=d['scripts'][name]=[job.result() for job in jobs]
            print('capture' if capture else 'sealed',name,results[0]['stdout'].strip(),flush=True)
    check_r4(d)
    return d
def publish():
    cleaned()
    t=get_tables()
    Path("PAIRED_512K.svg").write_text(figure(t))
    for k,rows in t.items():table(k+'.csv',rows)
    subprocess.run([sys.executable,'-I','-B','mutate_study54.py','--record'],env=dict(os.environ,**ENV),check=True)
    mutations=obj('MUTATIONS.json');count=verify_mutations(mutations)
    seal_release()
    if not Path('R4_PARITY.json').exists():
        d=parity_runs(True)
        dump('R4_PARITY.json',d)
    else:d=obj('R4_PARITY.json')
    t['GATES']=gate_rows(t,count,check_r4(d))
    table('GATES.csv',t['GATES'])
    from paper54 import report
    Path(REPORT).write_text(report(t,mutations,d))
    seal_release()
    print(summary(t),flush=True)
    check(d==parity_runs(False),'sealed R4 parity')
    subprocess.run(['sha256sum','--quiet','-c','SHA256SUMS'],check=True)
    print('All release hashes verified',len(exposed()))
if __name__=='__main__':publish()

"""Retire trained heads only after each required phase succeeds. Produce a reproducible release."""
from pathlib import Path
import sys,os,subprocess
os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path.cwd()))
from validation52 import *
def cleanup():
    if not Path('CLEANUP.json').exists():
        for name in ['fit_instruct','fit_base','test_instruct','test_base','live_retry' if Path('raw/live_winner.interruption.json').exists() else 'live_winner','serve_winner','density_load']:
            receipt=obj('raw/'+name+'.run.json')
            check(receipt['state']=='ok' and receipt['cleanup_bytes']==0 and bundle(name)[4][2]<=5,'worker release')
        lock=signed('LOCK')
        files={k:v for k,v in lock['artifacts'].items() if k.endswith('.pt')}
        check(sorted(Path(k) for k in files)==sorted(weights_present()) and len(files)==6,'trained files')
        for k,v in files.items():check(digest(k)==v,'unchanged heads')
        idle=int(subprocess.check_output(['nvidia-smi','--id=0','--query-gpu=memory.used','--format=csv,noheader,nounits']))
        check(0<=idle<=5,'board idle')
        for f in files:Path(f).unlink()
        dump('CLEANUP.json',dict(removed=files,idle_MiB=idle,recorded_ns=time.time_ns()))
    check(not weights_present(),'WEIGHTS')
def tables(t):
    for k,rows in t.items():
        if k in ['SPLITS','PROMPT_AUDIT','VALIDATION','DIRECTION_VALIDATION']:validate_csv(Path(k+'.csv').read_bytes(),rows,k)
        else:table(k+'.csv',rows)
def finalize(t,receipt):
    import figure52,paper52
    r4_check(receipt)
    muts=obj('MUTATIONS.json');mutation_check(muts)
    t['GATES']=gate_table(t,muts['count'],len(receipt['scripts'][SCRIPTS[0]]))
    validate_results(t)
    table('GATES.csv',t['GATES'])
    Path(figure52.NAME).write_text(figure52.render(t))
    Path('ASTRA52_GPU_REPORT.md').write_text(paper52.report(t))
    seal()
def publish():
    from run_r4 import record
    cleanup();checks();print('seal, choice and cleanup OK',flush=True)
    t=collect();tables(t)
    print('tables OK',flush=True)
    subprocess.run([sys.executable,'-I','-B',SCRIPTS[1],'--record'],env=dict(os.environ,CUDA_VISIBLE_DEVICES='',LC_ALL='C',PYTHONDONTWRITEBYTECODE='1'),check=True)
    receipt=obj('R4_PARITY.json') if Path('R4_PARITY.json').exists() else record()
    finalize(t,receipt)
    record()
if __name__=='__main__':publish()

import json,shutil,subprocess,sys
from pathlib import Path
src=Path(sys.argv[1]); base=Path(sys.argv[2])/'tamper'
shutil.rmtree(base,ignore_errors=True)
def run(name,fn):
    d=base/name; d.mkdir(parents=True)
    for x in('data','src'): shutil.copytree(src/x,d/x)
    fn(d/'data'); r=subprocess.run([sys.executable,'-I','-B',str(d/'src/verify.py')],capture_output=True,text=True)
    print(name,'exit',r.returncode,r.stdout.strip().splitlines()[-1] if r.stdout else r.stderr[-80:])
def j(f,g):
    def h(p):
        x=json.loads((p/f).read_text()); g(x); (p/f).write_text(json.dumps(x))
    return h
def c1(x): x['certificates'][0]['rows'][4][1]+=1
def c2(x): x['certificates'][-1]['code']=0
def m1(x): x['mutants'][5]['lean']=(x['mutants'][5]['lean']+1)%45
def m2(x): x['mutants'].pop()
run('claim',j('certificates.json',c1)); run('code',j('certificates.json',c2)); run('leancode',j('mutation_parity.json',m1)); run('drop',j('mutation_parity.json',m2))
run('axiom',lambda p:(p/'lean_axioms_receipt.txt').write_text((p/'lean_axioms_receipt.txt').read_text().replace('propext','sorryAx',1)))
run('verdicts',lambda p:(p/'lean_verdicts.txt').write_text((p/'lean_verdicts.txt').read_text().replace('19','18',1)))

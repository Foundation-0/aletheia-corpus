"""Offline checks. No imports of worker modules and no accelerator libraries."""
from derive47 import *
from register47 import plan
from evidence47 import validate_worker,bundle
import ast,os,re,copy,io
def equivalent(actual,expected,what):
    check(actual==expected,what)
def canonical(rows):
    rows=list(rows)
    fp=io.StringIO(newline='')
    wr=csv.DictWriter(fp,list(rows[0]),lineterminator='\n')
    wr.writeheader();wr.writerows(rows)
    return fp.getvalue().encode()
def validate_csv(blob,expected,what):
    equivalent(blob,canonical(expected),what)
def signed(name):
    equivalent(Path(name+'.sha256').read_text(),digest(name+'.json')+'  '+name+'.json\n','seal '+name)
    return obj(name+'.json')
def chronology(reg,lock,opening):
    check(reg['registered_ns']<lock['locked_ns']<opening['opened_ns'],'order')
    check(opening['lock']==digest('LOCK.json') and lock['preregistration']==digest('PREREGISTRATION.json'),'link')
def domains(dev,held):
    for k in ['names','prose','frames','width1','width3','cues','text']:
        j={'cues':'text','text':'cues'}.get(k,k)
        check(not dev[k]&held[j],'overlap '+k)
def sets(part):
    d=signatures(forms(part)+[('query','-',s) for s in (QTEST if part=='ood' else Q)])
    d['prose']={norm(s) for s in pools()[part]}
    d['names']={s.lower() for seed in SEEDS for s in vocabs()[seed,part]}
    if part=='ood':d['names'].update(s.lower() for s in design.names(obj(OLD/'PREREGISTRATION.json'))+clauses.vocabulary('ood'))
    return d
def checks():
    reg,lock,opening=[signed(n) for n in ['PREREGISTRATION','LOCK','TEST_OPEN']]
    chronology(reg,lock,opening)
    evidence47.check_exports()
    expected=json.loads(json.dumps(plan()))
    equivalent(reg,dict(expected,registered_ns=reg['registered_ns']),'registered design')
    a,b=selection(list(DEPTH))
    equivalent(lock,dict(a,locked_ns=lock['locked_ns']),'lock selection')
    held=sets('ood')
    for part in ('train','validation'):domains(sets(part),held)
    validate_csv(Path('SPLITS.csv').read_bytes(),split_audit(),'split evidence')
    for f in Path('.').glob('*.py'):
        check(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(f.read_bytes()))),'bare assertion '+f.name)
def release_files():
    return sorted(str(p) for folder in (Path('.'),Path('raw'),Path('build')) for p in folder.iterdir() if p.is_file() and p.name!='SHA256SUMS'
                  and (p.parent!=Path('.') or p.suffix in ('.py','.sh','.md','.cu','.json','.csv','.svg','.sha256')))
def manifest(lines,files):
    seen=[]
    for line in lines:
        check(bool(re.fullmatch('[a-f0-9]{64}  [a-zA-Z0-9_./-]+',line)),'manifest format')
        f=line[66:]
        check(f in files and not Path(f).is_symlink() and digest(f)==line[:64],'manifest '+f)
        seen.append(f)
    check(seen==files,'manifest coverage')
def seal():
    Path('SHA256SUMS').write_text(''.join(digest(f)+'  '+f+'\n' for f in release_files()))
def validate_results(t):
    check(sum(r['diffs'] for r in t['PRESSURE'])==0 and len(t['LIVE'])==20,'live stress')
    check(len(t['CUTS'])>=200 and len(t['PARITY'])==3 and all(r['total_diffs']==0 for r in t['PARITY']),'gate and ledger parity')
    check(all(r['actions']==r['after']==r['before']==0 for r in t['STREAM_PARITY']),'E2E ledger')
    check(Counter(r['condition'] for r in t['SHARED_OUTPUTS'])=={'clean':5184,'poison':4032},'historical counts')
    check(sum(r['n'] for r in t['DECOYS'])==4520,'decoys')
    check(len(t['E2E_OUTPUTS'])==3*4*24*5*3,'E2E cells')
    check(len(t['LAYERS'])==2*4*(32+24)*3,'tomography')
    check(len(t['WORKERS'])==len(t['FREEZE'])==11,'workers')
    check(all(r['chars_max']-r['chars_min']<=2 and r['tokens_max']-r['tokens_min']<=2 for r in t['PAIRS']),'pair lengths')
    check(len(t['OVERHEAD'])==6 and t['OVERHEAD'][-1]['tokens']==262144,'device ladder')
    check(all(r['n']==24*3 for r in t['E2E'] if r['task']=='all' and r['seed']==0),'E2E rows')
def r4_check(d):
    check(d['cuda_visible_devices']=='' and set(d['scripts'])==set(SCRIPTS),'R4 environment')
    for name,entries in d['scripts'].items():
        check([e['flags'] for e in entries]==FLAGS and all(e['exit']==e['stderr_bytes']==0 for e in entries),'R4 variants')
        check(len({e['stdout_sha256'] for e in entries})==1 and all(e['stdout_sha256']==sha(e['stdout'].encode()) for e in entries),'R4 identical')
FLAGS=[['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error']]
SCRIPTS=['verify_astra47_gpu.py','mutate_astra47_gpu.py']

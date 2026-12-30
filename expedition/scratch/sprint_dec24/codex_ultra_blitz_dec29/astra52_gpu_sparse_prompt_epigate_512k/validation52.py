"""Shared production validators. Negative controls call the same checks on modified inputs."""
from derive52 import *
from register52 import plan
from evidence52 import validate_worker,bundle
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
@lru_cache(None)
def sets(part):
    q={'train':Q,'validation':QV,'ood':QTEST}[part]
    d=signatures(forms(part)+[('query','-',s) for s in q])
    d['prose']={norm(s) for s in (pools()[part] if part=='ood' else filler(part))}
    if part!='ood':d['text'].update(w for s in d['prose'] for w in s.split())
    d['names']={s.lower() for seed in SEEDS for s in vocabs()[seed,part]}
    return d
def check_choice(lock,selected):
    equivalent({k:v for k,v in lock.items() if k!='locked_ns'},selected,'choice replay')
def checks():
    reg,lock,opening=[signed(n) for n in ['PREREGISTRATION','LOCK','TEST_OPEN']]
    chronology(reg,lock,opening)
    signed('DENSITY_PLAN')
    equivalent(reg,json.loads(json.dumps(dict(plan(),registered_ns=reg['registered_ns']))),'registration')
    check_choice(lock,selection()[0])
    for a,b in itertools.combinations(['train','validation','ood'],2):domains(sets(a),sets(b))
    for f in Path('.').glob('*.py'):
        check(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(f.read_bytes()))),'bare assertion '+f.name)
    check(not weights_present(),'unreleased weights')
    receipt=obj('CLEANUP.json')
    equivalent(receipt['removed'],{k:v for k,v in lock['artifacts'].items() if k.endswith('.pt')},'removed weights')
    check(len(receipt['removed'])==6 and 0<=receipt['idle_MiB']<=5,'idle')
    for model in MODELS:
        check(len(set(obj('raw/'+model+str(i)+'.val.json')['mix_weights'][1] for i in SEEDS))==3,'distinct fits')
    check(reg['guard_sha256']==digest(Path.home()/'Projects/expedition/scripts/host_resource_guard.py'),'guard identity')
    check(archived('SPLITS.csv').read_bytes()==Path('SPLITS.csv').read_bytes(),'same splits')
    archived('OOM.csv')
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
    check(sum(r['steps'] for r in t['PRESSURE'])==49152 and len(t['LIVE'])==35,'live stress')
    check(len(t['CUTS'])==240 and len(t['PARITY'])==3 and all(z['prefix']>0 for z in t['CUTS']),'prefix')
    check(sum(z['status']=='ok' for z in t['WORKERS'])==7 and len(t['FREEZE'])==11,'attempts')
    check(len(t['PREDICTIONS'])==6*(456+912+1536),'bank sizes')
    check(len(t['PAIRS'])==2*576,'matched sizes')
    check(len(t['OVERHEAD'])==5 and t['OVERHEAD'][-1]['tokens']==524288,'device ladder')
    check(all(r['n']==72 for r in t['E2E'] if r['task']=='all' and r['seed']==0),'E2E rows')
    check(len(t['E2E_OUTPUTS'])==5*72*5*2 and len(t['STREAM_PARITY'])==3,'full grid')
    check(len(t['PAIRED'])==25 and len(t['TOKEN_AUDIT'])==27,'archived pairings')
    for k,n in [('grid_clean',4608),('grid_512',1152),('plain',504),('retraction',288),('ended',72),('update',144),('prose',18012)]:
        for a in ['LOCKED','SPAN-PTR','DIR']:check(extractor(t,k,a)['n']==n,'denominator')
    check(len(t['PROMPT_AUDIT'])==4 and len(t['SPLITS'])==21,'audit coverage')
    check(len(t['ANATOMY'])==8,'failure anatomy')
    for row in t['GATES']:
        if row['group']=='G0':check(row['result']=='PASS','integrity '+row['criterion'])
def r4_check(d):
    check(d['cuda_visible_devices']=='' and d['PYTHONDONTWRITEBYTECODE']=='1' and d['LC_ALL']=='C' and set(d['scripts'])==set(SCRIPTS),'R4 environment')
    for name,entries in d['scripts'].items():
        check([e['flags'] for e in entries]==FLAGS and all(e['exit']==e['stderr_bytes']==0 for e in entries),'R4 variants')
        check(len({e['stdout_sha256'] for e in entries})==1 and all(e['stdout_sha256']==sha(e['stdout'].encode()) and e['stdout']==expected_output(name) for e in entries),'R4 identical')
FLAGS=[['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error']]
SCRIPTS=['verify_study52.py','mutate_study52.py']
def expected_output(name):
    n=obj('MUTATIONS.json')['count']
    if name==SCRIPTS[0]:return f'ASTRA-52 verified | 2 frozen models | 6 fits | 1800 paired branches | 35 direct replays | 240 cuts | {n} killed mutations | scientific targets in GATES.csv\n'
    return f'ASTRA-52 mutations | {n} killed | 0 survivors | 0 crashes | 100%\n'
def mutation_check(d):
    check(len(set(d['killed']))==len(d['killed'])==d['count']>=250 and not d['survivors'] and not d['crashes'],'mutations')

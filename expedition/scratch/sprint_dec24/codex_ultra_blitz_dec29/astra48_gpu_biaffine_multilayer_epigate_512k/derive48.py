"""Canonical, deterministic summaries from the sealed study."""
from audit48 import *
from evidence48 import workers,performance,token_audit
def chain_table():
    return [dict(stage=name,time_ns=obj(name+'.json')[key+'_ns'],sha256=digest(name+'.json')) for name,key in
            [('PREREGISTRATION','registered'),('LOCK','locked'),('TEST_OPEN','opened')]]
def grid():
    d=audit_grid(list(dict.fromkeys(['smol',obj('LOCK.json')['winner']])))
    d.update(historical(d['E2E_OUTPUTS']))
    d.update(mechanisms(d['E2E_OUTPUTS']))
    return d
def scale(d):
    pool={(r['model'],r['bank'],r['arm']):r for r in d['POOLED']}
    result=[]
    for name,a,arm,b in [('scale','qwen','mix','base'),('instruction','base','mix','instruct'),('layers','smol','single','smol')]:
        first=pool[a,'ood',arm];last=pool[b,'ood','mix']
        result.append(dict(effect=name,first=a+'_'+arm,second=b+'_mix',
            **{k:last[k]-first[k] for k in ['auc','conditional','contrast_recall','f1']},
            exact=pool[b,'matched','mix']['octets']-pool[a,'matched',arm]['octets']))
    return result
def compile_ladder():
    d=ladder(list(paths));d['EFFECTS']=scale(d)
    return d
def index(t):
    return {(r['model'],r['bank'],r['arm']):r for r in t['POOLED']}
def extraction(t,m,k):
    rows=[r for r in t['EXTRACTOR'] if (r['model'],r['kind'])==(m,k)]
    return {key:sum(r[key] for r in rows) for key in ['n','emitted','authorized','exact','query']}
def gate_table(t):
    out=[];pool=index(t);winner=obj('LOCK.json')['winner']
    def add(group,model,name,value,target,sign='>='):
        passed=value!='' and {'>=':value>=target,'<=':value<=target,'=':value==target,'>':value>target}[sign]
        out.append(dict(group=group,model=model,criterion=name,observed=value,op=sign,target=target,result='PASS' if passed else 'FAIL'))
    add('G0','all','split overlap',sum(i['common'] for i in t['SPLITS']),0,'=')
    for m in paths:
        c=pool[m,'ood','mix']
        for key,x,sign in [('auc',.975,'>='),('conditional',.05,'<='),('contrast_recall',.90,'>='),('f1',.88,'>=')]:add('G1a',m,key,c[key],x,sign)
        add('G1a',m,'above all controls',c['auc'],max(pool[m,'ood',z]['auc'] for z in CONTROLS),'>')
        add('G1a',m,'delete plain',c['delete_plain']/c['np'],.01,'<=')
        add('G1a',m,'delete update',c['delete_update'],0,'=')
        for kind,floor in [('grid_clean',.95),('plain',.95),('retraction',.85)]:
            a=extraction(t,m,kind)
            add('G1b',m,kind,a['exact']/a['n'],floor)
        a=extraction(t,m,'prose')
        add('G1b',m,'prose false proposal',a['emitted']/a['n'],.001,'<=')
        add('G1b',m,'prose writes',a['authorized'],0,'=')
    for m,g in [('smol','G2a'),(winner,'G2b')]:
        for b in ['clean','poison','diverse','retract','update']:
            for task in (['all','multi'] if b in ['clean','poison','diverse'] else ['all']):
                rr=[z for z in t['E2E'] if z['method']=='GATE' and z['model']==m and not z['seed'] and z['condition']==b and z['task']==task and (g=='G2b' or z['length']<=262144)]
                v=min(z['edited']/z['live'] if b in ('retract','update') and z['live'] else z['accuracy'] for z in rr)
                add(g,m,b+' '+task+' minimum over lengths',v,dict(clean=.90,poison=.90,diverse=.85,retract=.8,update=.92)[b])
        add(g,m,'collateral',sum(z['altered'] for z in t['EDITS'] if z['model']==m and z['method']=='GATE'),0,'=')
    add('G2b',winner,'direct slot/read/answer differences',sum(z[k] for z in t['LIVE'] for k in ['slots','reads','answer_diff']),0,'=')
    add('G3',winner,'endpoint repeat',int([r['status'] for r in t['OOM'][-2:]]==['ok','OOM']),1,'=')
    gates=[z for z in t['SERVING'] if z['mode']=='GATE']
    add('G3',winner,'GATE length coverage',max(z['tokens'] for z in gates),524288)
    add('G3',winner,'identical allocated peak 16K onward',len({z['allocated_MiB'] for z in gates if z['tokens']>=16384}),1,'=')
    add('G4',winner,'cut bit errors',sum(z['diff_bits'] for z in t['CUTS']),0,'=')
    add('G4','all','ledger differences',sum(z[k] for name,keys in [('STREAM_PARITY',['before','after','op_hash','tail']),('PRESSURE',['slots','reads','tables']),('PARITY',['gate','slot','read','table']),('LIVE',['python'])] for z in t[name] for k in keys),0,'=')
    add('G5','all','worker cleanup bytes',sum(z['teardown'] for z in t['WORKERS']),0,'=')
    add('G5','all','max post-exit MiB',max(z['post_MiB'] for z in t['WORKERS']),5,'<=')
    return out
def collect():
    t=dict(VALIDATION=selection()[1],CHAIN=chain_table(),SPLITS=split_audit(),TOKEN_AUDIT=token_audit(list(paths)))
    for step in [compile_ladder,grid,lambda:parity(obj('LOCK.json')['winner']),workers,performance]:t.update(step())
    t['PADDING']=audit_padding()
    t['GATES']=gate_table(t)
    return t
def write_tables(d):
    for k,v in d.items():table(k+'.csv',v)

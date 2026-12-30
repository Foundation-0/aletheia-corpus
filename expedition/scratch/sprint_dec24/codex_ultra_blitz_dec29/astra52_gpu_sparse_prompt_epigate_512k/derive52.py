"""Build canonical CSV tables from the local receipts. Pure standard library."""
from audit52 import *
from evidence52 import workers,performance,token_audit,density
from compare52 import *
import operator
def chain_table():
    return [dict(stage=name,time_ns=obj(name+'.json')[key+'_ns'],sha256=digest(name+'.json')) for name,key in
            [('PREREGISTRATION','registered'),('LOCK','locked'),('TEST_OPEN','opened')]]
def e2e(t,n,b,g='all'):
    z,=[r for r in t['E2E'] if r['seed']==0 and r['method']=='GATE' and r['length']==n and r['condition']==b and r['task']==g]
    return z
def index(t):
    return {(r['model'],r['bank'],r['arm']):r for r in t['POOLED']}
def extractor(t,kind,arm='LOCKED'):
    z,=[r for r in t['EXTRACTOR'] if r['seed']==0 and r['arm']==arm and r['kind']==kind]
    return z
def gate_table(t,mutation_count,r4_count):
    rows=[]
    def add(group,name,x,op,target):
        passed={'=':operator.eq,'<=':operator.le,'>=':operator.ge,'>':operator.gt,'<':operator.lt}[op](x,target)
        rows.append(dict(group=group,criterion=name,observed=x,op=op,target=target,result='PASS' if passed else 'FAIL'))
    add('G0','split intersections',sum(z['common'] for z in t['SPLITS']),'=',0)
    add('G0','prompt hits',sum(z[k] for z in t['PROMPT_AUDIT'] for k in ['common','extra_hits','frame_hits']),'=',0)
    times=[r['time_ns'] for r in t['CHAIN']]
    add('G0','strict chronology',int(times[0]<times[1]<times[2]),'=',1)
    add('G0','frozen offline checkpoints',len({r['model'] for r in t['FREEZE'] if r['before']==r['after'] and not r['trainable']}),'=',2)
    pool=index(t);v=pool['instruct','ood','hybrid']
    add('G1a','AUROC',v['auc'],'>=',.985)
    add('G1a','above controls',v['auc'],'>',max(pool['instruct','ood',k]['auc'] for k in CONTROLS))
    for k,op,limit in [('conditional','<=',.03),('contrast_recall','>=',.92),('f1','>=',.9)]:add('G1a',k,v[k],op,limit)
    add('G1a','plain to R',v['delete_plain']/v['np'],'<=',.01)
    add('G1a','update to R',v['delete_update'],'=',0)
    add('G1a','N to R',v['non_delete']/v['negative'],'<=',.01)
    for k,limit in [('grid_clean',.95),('plain',.95),('retraction',.92)]:
        r=extractor(t,k)
        add('G1b',k,r['exact']/r['n'],'>=',limit)
    add('G1b','unique prose proposed',extractor(t,'prose')['distinct_prose_fp'],'=',0)
    for b,target in [('clean',.90),('poison',.90),('diverse',.85)]:add('G2a',b+' 512K',e2e(t,524288,b)['accuracy'],'>=',target)
    for b,limit in [('retract',.85),('update',.92)]:
        group=[e2e(t,n,b) for n in LENGTHS]
        add('G2a','minimum live '+b,min(ratio(z['edited'],z['live']) for z in group),'>=',limit)
    add('G2a','collateral on edits',sum(z['altered'] for z in t['EDITS'] if z['method']=='GATE'),'=',0)
    for k in ['slots','reads','answer_diff','action_hash_delta']:add('G2b',k,sum(z[k] for z in t['LIVE']),'=',0)
    peaks=[z['allocated_MiB'] for z in t['SERVING'] if z['mode']=='CASCADE-512K']
    add('G3','length coverage',max(z['tokens'] for z in t['SERVING'] if z['mode']=='CASCADE-512K'),'=',524288)
    add('G3','distinct peaks',len(set(peaks)),'=',1)
    add('G3','peak MiB',max(peaks),'<=',3550)
    for k in ['wall_pct','energy_pct']:add('G3',k,t['OVERHEAD'][-1][k],'<',5)
    add('G4','cut bits',sum(z['diff_bits'] for z in t['CUTS']),'=',0)
    for name,keys in [('STREAM_PARITY',['before','after','op_hash','tail']),('PRESSURE',['slots','reads','tables']),('PARITY',['gate','slot','read','table']),('LIVE',['python'])]:
        add('G4',name,sum(z[k] for z in t[name] for k in keys),'=',0)
    add('G5','mutations killed',mutation_count,'>=',250)
    add('G5','R4 variants per script',r4_count,'=',3)
    add('G5','teardown bytes',sum(z['teardown'] for z in t['WORKERS']),'=',0)
    add('G5','max idle MiB',max(z['post_MiB'] for z in t['WORKERS']),'<=',5)
    add('G5','weight files',len(weights_present()),'=',0)
    return rows
def weights_present():
    return [p for p in Path('.').rglob('*') if p.suffix in ['.pt','.npy','.pth','.npz','.safetensors','.ckpt']]
def tasks_and_banks():
    _,val,op=selection()
    t=dict(VALIDATION=val,DIRECTION_VALIDATION=op,CHAIN=chain_table(),SPLITS=split_audit(),PROMPT_AUDIT=prompt_audit(),TOKEN_AUDIT=token_audit(MODELS))
    t.update(ladder());t['ANATOMY']=anatomy(t);t['DISAGREEMENTS']=disagreements(t['PREDICTIONS'])
    t.update(extraction());t['LINEAR_REPLAY']=paired_linear()
    t.update(ARCHIVE_LINEAR=historical_gates(),UNCALIBRATED=uncalibrated(),SCOPE=scope_check(),OFF_TARGET=off_target(),FLOW=write_flow())
    t.update(audit_grid(['instruct']));t['PAIRED']=paired_grid(t['E2E_OUTPUTS'])
    return t
def collect():
    t=tasks_and_banks()
    t.update(parity('instruct'));t.update(workers());t.update(performance());t['DENSITY']=density()
    return t

"""Checks shared by the offline verifier and fault injection suite."""
from pathlib import Path
from evidence54 import *
from audit54 import *
from diagnostic54 import run as archive_audit,D as PREV52
import diagnostic_filter
import io
PREV48=Path('../astra48_gpu_biaffine_multilayer_epigate_512k')
def verify_chain(pr,lock,opened):
    check(pr['registered_ns']<lock['locked_ns']<opened['opened_ns'],'chronology')
    check(lock['preregistration']==digest('PREREGISTRATION.json') and opened['lock']==digest('LOCK.json'),'chain')
    check(pr['seeds']==list(SEEDS) and pr['lengths']==list(LENGTHS) and pr['prompts']==PROMPTS,'frozen stimuli')
    check(pr['models']==obj('MODELS.json')['models'],'registered models')
    check(pr['quarantine']['cue_count']==37 and pr['quarantine']['cue_sha']==held_digest(),'cue commitment')
def held_digest():return sha(' '.join(sorted(held()[0]['cues'])).encode())
def validate_choice(lock,expected):
    for k in ['winner','arm','threshold','choices','scores']:
        check(lock[k]==expected[k],'lock reproduction '+k)
def verify_bank(rows):
    check(len(rows)==384,'bank size')
    audit(rows)
    for j in range(0,len(rows),8):
        group=rows[j:j+8]
        check([r[0] for r in group]==GROUPS and len({(r[1],tuple(r[2]),r[3]) for r in group})==1,'octet controls')
        check(len({r[-1] for r in group})==8,'duplicate')
def verify_development():
    seals()
    pr,lock,op=[obj(f+'.json') for f in ['PREREGISTRATION','LOCK','TEST_OPEN']]
    verify_chain(pr,lock,op)
    check(pr==dict(plan(),registered_ns=pr['registered_ns']),'preregistered inputs')
    check(lock['sources']=={f:digest(f) for f in SOURCES},'execution code pin')
    check(set(lock['artifacts'])=={root(m,s)+e for m in MODELS for s in SEEDS for e in ['.val.json','.pt']},'artifacts')
    for s in SEEDS:
        rows=list(validation(s));verify_bank(rows)
        for m in MODELS:
            f=root(m,s)+'.val.json'
            check(digest(f)==lock['artifacts'][f],'fit seal')
            d=obj(f);check_rows(d,384)
            check(len(d['stage'])==(1704 if m=='instruct' else 384),'validation stages')
            for p,l,u in d['stage']:
                if m=='instruct':provenance(p)
                else:check(p is None,'shared pointer')
    choice,grid=selection()
    validate_choice(lock,choice)
    rows=[]
    for key,gates in lock['choices'].items():
        for name,r in gates.items():
            rows.append(dict(model=key[:-5],seed=int(key[-5:]),arm=name,score=r['composite'],correct=r['correct'],false_A=r['false_A'],
                triplets=r['triplets'],r_f1=r['r_f1'],auc=r['auc'],**dict(zip(GROUPS,r['hits'],strict=True)),
                **{k:r['w'].get(k,'') for k in ['T','a','d','weak','strong']}))
    return dict(POINTER_GRID=grid,VALIDATION=rows,CHAIN=[dict(stage=f,time_ns=obj(f+'.json')[t],sha256=digest(f+'.json')) for f,t in
           [('PREREGISTRATION','registered_ns'),('LOCK','locked_ns'),('TEST_OPEN','opened_ns')]])
def diagnostic_audit():
    check(obj('DIAGNOSTIC.json')==archive_audit(),'initial audit')
    rows=[]
    for tag,source in [('SHADOW',diagnostic_filter),('SHADOW_STRICT',sys.modules['quarantine54'])]:
        d=obj(tag+'.json')
        check(sum(d['patterns'].values())==384 and d['seed']==SEEDS[0],'refit')
        for part,nq,np in [('train',720,1000),('validation',120,240)]:
            bank=source.original(SEEDS[0],part)+list(source.extras(SEEDS[0],part,nq,np))
            check(source.audit(bank)==d[part],'diagnostic bank')
            vocab=set(w for *_,s in bank for w in words(s))
            rows.append(dict(run=tag,part=part,rows=len(bank),cue_hits=len(vocab&held()[0]['cues']),
                             primary_stem_hits=sum(not diagnostic_filter.permitted(w) for w in vocab),
                             snowball_exclusions=sum(sha(w.encode()) in SNOW for w in vocab),
                             entity_only=d['patterns'].get('00010',0) if part=='validation' else ''))
    return rows
def history():
    out=[]
    for ver,folder,arm in [(48,PREV48,'mix'),(52,PREV52,'hybrid')]:
        manifest={f:h for h,f in (r.split('  ',1) for r in (folder/'SHA256SUMS').read_text().splitlines())}
        def archived(key):
            f=key+'.csv';check(manifest[f]==digest(folder/f),'archive '+f)
            return readcsv(folder/f)
        v,=[r for r in archived('POOLED') if (r['model'],r['bank'],r['arm'])==('instruct','ood',arm)]
        x=[r for r in archived('EXTRACTOR') if (r.get('model')=='instruct' if ver==48 else r['seed']=='0' and r['arm']=='LOCKED')]
        e={r['condition']:r for r in archived('E2E') if r['seed']=='0' and r['model']=='instruct' and r['task']=='all' and r['method']=='GATE' and r['length']=='524288'}
        a=archived('OVERHEAD')[-1];b=archived('SERVING')[-1]
        d=dict(study=ver,arm=arm,**{k:v[k] for k in ['auc','f1','contrast','nc','cond_fp','proposed','fp','negative']})
        for k in ('grid_clean','plain','retraction','prose'):
            name='grid_all' if ver==52 and k=='grid_clean' else k
            matches=[r for r in x if r['kind']==name]
            d[k]=sum(int(r['exact']) for r in matches)
            d[k+'_n']=sum(int(r['n']) for r in matches)
        for k in BRANCHES:d[k]=int(e[k]['hits'])
        for k in ['retract','update']:
            for col in ['edited','live']:d[k+'_'+col]=int(e[k][col])
        d.update(peak=b['allocated_MiB'],speed=b['tok_s'],wall=a['wall_pct'],energy=a['energy_pct'],
            replay_delta=sum(sum(int(r[k]) for k in ['slots','reads','answer_diff']) for r in archived('LIVE')))
        out.append(d)
    return out
def csv_bytes(rows):
    stream=io.StringIO(newline='')
    w=csv.DictWriter(stream,list(rows[0]),lineterminator='\n');w.writeheader();w.writerows(rows)
    return stream.getvalue().encode()
def verify_table(name,actual,rows):
    check(actual==csv_bytes(rows),name+' reconstruction')
def weights():
    return [str(p) for p in Path('.').rglob('*') if p.suffix in ('.pt','.npy','.pth','.npz','.safetensors','.ckpt','.bin','.onnx','.pkl','.gguf')]
def cleaned():
    lock=obj('LOCK.json')
    expected={f:h for f,h in lock['artifacts'].items() if f.endswith('.pt')}
    cleanup=obj('CLEANUP.json')
    check(cleanup['removed']==expected and not weights() and cleanup['weights']==0,'temporary heads')
    check(cleanup['time_ns']>int(Path('raw/serve_dense.post_mib').read_text().split()[0]),'cleanup order')
def equal_action(gpu,expected):
    check(gpu==expected,'ledger action')
def expected_pressure():
    modes=['FIFO','SPAN','GATE']
    for mode,(runs,table_bytes) in zip(modes,load('raw/pressure.gz'),strict=True):
        for i,actions in enumerate(runs):
            tab=Ledger(mode)
            for j,(ev,gpu) in enumerate(zip(pressure(i),actions,strict=True)):
                yield mode,i,j,gpu,runstep(tab,event(ev))
def replay_proof():
    for mode,i,j,gpu,ref in expected_pressure():equal_action(gpu,ref)
def pooled(t,m,a,bank='ood'):
    row,=[r for r in t['POOLED'] if r['model']==m and r['arm']==a and r['bank']==bank]
    return row
def extractor(t,key):
    row,=[r for r in t['EXTRACTOR'] if r['seed']==0 and r['kind']==key]
    return row
def cell(t,n,b,name='GATE'):
    row,=[r for r in t['E2E'] if r['seed']==0 and r['method']==name and r['length']==n and r['condition']==b and r['task']=='all']
    return row
def gate_rows(t,mutation_count,r4):
    out=[]
    def add(g,k,v,s,h):
        passed={'=':operator.eq,'<=':operator.le,'>=':operator.ge,'>':operator.gt,'<':operator.lt}[s](v,h)
        out.append(dict(gate=g,criterion=k,observed=v,op=s,target=h,result='PASS' if passed else 'FAIL'))
    pr=obj('PREREGISTRATION.json');lock=obj('LOCK.json')
    add('G0','registered cue and stem hits',sum(r['cue_hits']+r['stem_hits'] for r in pr['quarantine']['banks'].values()),'=',0)
    add('G0','diagnostic Snowball word types by split',sum(r['snowball_exclusions'] for r in t['DIAGNOSTICS']),'=',0)
    add('G0','held cue count',pr['quarantine']['cue_count'],'=',37)
    add('G0','frozen offline models',len({r['before'] for r in t['WORKERS'] if r['before']==r['after']}),'=',2)
    v=pooled(t,'instruct',lock['arm'])
    add('G1a','AUROC',v['auc'],'>=',.985)
    add('G1a','above lexical controls',v['auc'],'>',max(pooled(t,'instruct',a)['auc'] for a in CONTROLS))
    for k,op,limit in [('conditional','<=',.03),('contrast_recall','>=',.92),('f1','>=',.90)]:add('G1a',k,v[k],op,limit)
    add('G1a','plain to R',v['delete_plain']/v['np'],'<=',.01)
    add('G1a','update to R',v['delete_update'],'=',0)
    add('G1a','N to R',v['non_delete']/v['negative'],'<=',.01)
    for key,limit in [('grid_all',.95),('plain',.95),('retraction',.92)]:
        row=extractor(t,key)
        add('G1b',key,row['exact']/row['n'],'>=',limit)
    add('G1b','distinct prose density',extractor(t,'prose')['distinct_prose_fp']/6004,'<=',.005)
    for b,n in [('clean',65),('poison',65),('diverse',62)]:add('G2a',b+' 512K',cell(t,524288,b)['hits'],'>=',n)
    for b,h in [('retract',.85),('update',.92)]:
        data=[cell(t,n,b) for n in LENGTHS]
        add('G2a','minimum live '+b,min(ratio(r['edited'],r['live']) for r in data),'>=',h)
    add('G2a','edit collateral',sum(r['altered'] for r in t['EDITS'] if r['method']=='GATE'),'=',0)
    add('G2a','all off-target changes',sum(r[k] for r in t['OFF_TARGET'] for k in ['inserted','deleted','changed']),'=',0)
    add('G2b','branches',len(t['LIVE']),'=',35)
    add('G2b','steps',sum(r['clauses'] for r in t['LIVE']),'>=',511904)
    for k in ['raw','args','gate','slots','reads','answer_diff','action_hash_delta','discrete_table_diff','priority_table_diff']:
        add('G2b',k,sum(r[k] for r in t['LIVE']),'=',0)
    peak=[r['allocated_MiB'] for r in t['SERVING'] if r['mode']=='WINNER-512K' and r['pair']!=7]
    add('G3','main peak levels',len(set(peak)),'=',1)
    add('G3','main allocated MiB',max(peak),'<=',3500)
    add('G3','512K pooled tok/s',t['OVERHEAD'][-1]['tok_s'],'>=',5000)
    for k in ['wall_pct','energy_pct']:add('G3',k,t['OVERHEAD'][-1][k],'<',5)
    add('G4','prefix bit differences',sum(r['diff_bits'] for r in t['CUTS']),'=',0)
    add('G4','changed suffixes',sum(r['changed'] for r in t['CUTS']),'=',240)
    for name,keys in [('STREAM_PARITY',['before','after','op_hash','tail']),('PRESSURE',['slots','reads','tables']),('PARITY',['gate','slot','read','table']),('LIVE',['python'])]:
        add('G4',name,sum(z[k] for z in t[name] for k in keys),'=',0)
    add('G5','interrupted workers',sum(r['exit']!=0 for r in t['WORKERS']),'=',0)
    add('G5','worker elapsed max',max(r['elapsed'] for r in t['WORKERS']),'<=',600)
    add('G5','teardown bytes',sum(r['cleanup_bytes'] for r in t['WORKERS']),'=',0)
    add('G5','post-exit MiB',max(r['post_MiB'] for r in t['WORKERS']),'<',50)
    add('G5','weight files',len(weights()),'=',0)
    add('G5','mutations killed',mutation_count,'>=',500)
    add('G5','R4 modes per script',r4,'=',3)
    return out
def get_tables():
    t=verify_development()
    t.update(WORKERS=worker_table(),DIAGNOSTICS=diagnostic_audit(),PRIOR=history())
    t.update(ablations());t.update(extraction())
    t.update(audit_grid(['instruct']));t.update(parity('instruct'))
    t.update(paired_proposals());t.update(VETO_AUDIT=veto_audit(),ROUTING=routing_effect(),RAW_PROPOSALS=raw_proposals(),OFF_TARGET=off_target(),POLARITY=polarity(t),PAIRED=paired(t))
    t.update(serving());replay_proof();t.update(BYTE_TOKENS=byte_tokens(),WEIGHT_AUDIT=cpu_model_check(),TOKEN_AUDIT=length_audit())
    for n in LENGTHS:
        for b in BRANCHES:check(cell(t,n,b)['n']==72,'trial denominator')
    return t
def paired_proposals():
    """Evaluate the previous clean operands on the identical clean facts, after test lock."""
    manifest={f:h for h,f in (r.split('  ',1) for r in (PREV52/'SHA256SUMS').read_text().splitlines())}
    ct=defaultdict(Counter);flow=defaultdict(Counter)
    for seed in SEEDS:
        f=root('instruct',seed)+'.events'
        check(digest(PREV52/f)==manifest[f],'old events pin')
        prior={s:event(p) for s,p in zip(textbank('instruct',seed),struct.iter_unpack('<5q',(PREV52/f).read_bytes()),strict=True)}
        _,_,bank=read_bank('instruct',seed)
        for tr in cases(seed):
            for j,s in zip([0]+random_order(tr),tr['base'],strict=True):
                a,r,b=tr['facts'][j]
                def state(op):
                    x,rs,y,*_=op
                    if not y:return 'missing'
                    if (x,rs,y)==(a,[r],b):return 'exact'
                    if (y,rs,x)==(a,[r],b):return 'reversed'
                    return 'other'
                old=state(prior[s]);new=state(bank[s])
                for n in (tr['t'],0):ct[n,old].update(n=1,exact=new=='exact',missing=new=='missing',reversed=new=='reversed',other=new=='other')
            a,r,b=tr['facts'][tr['hops']-1]
            for branch in ['retract','update']:
                s,=tr['branches'][branch]
                y=b if branch=='retract' else tr['new']
                x,rs,dst,priority,g=bank[s];target_action=2 if branch=='retract' else 0
                ok=(x,rs,dst)==(a,[r],y)
                for n in (tr['t'],0):
                    flow[n,branch].update(n=1,absent=not dst,reversed=(dst,rs,x)==(a,[r],y),exact=ok,correct_routing=g==target_action,
                        key_and_correct=(x,rs)==(a,[r]) and g==target_action,exact_and_correct=ok and g==target_action,exact_wrong_gate=ok and g!=target_action,wrong_correct_gate=not ok and g==target_action,
                        both_wrong=not ok and g!=target_action)
    check(ct[0,'missing']['n']==586 and ct[0,'exact']['n']==5165 and ct[0,'reversed']['n']==9,'clean baseline')
    return dict(PAIRED_PROPOSALS=[dict(length=n,previous=k,**v) for (n,k),v in sorted(ct.items())],
        EDIT_FLOW=[dict(length=n,condition=k,**v) for (n,k),v in sorted(flow.items())])

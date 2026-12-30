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

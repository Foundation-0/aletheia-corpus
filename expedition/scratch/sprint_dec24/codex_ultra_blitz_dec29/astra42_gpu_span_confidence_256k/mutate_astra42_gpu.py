"""CPU-only negative controls. Tamper in memory, leaving the sealed release intact."""
import os,sys,json,bisect,copy,ast,hashlib,operator
from pathlib import Path
if __name__=='__main__':os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path(__file__).resolve().parent))
from storage import check,read
from seal import inventory,manifest,verify_manifest,seal
from audit_long import parity,eventcheck,attribution,evidence
from audit_perf import check_stream,step_check,integrate,resource
from audit_stress import intervention,actual
from audit_grid import control,cut
from replay import replay,emitted
from challenges import probes,challenges,overflow
from design import SEEDS,names,split,generate
from dataio import match,encoded,csvbytes,records
from context42 import Context
from collections import Counter
import prose,lengths

def campaign():
    ctx=Context()
    ctx.preflight()
    seed=SEEDS[0]
    pool=prose.pool(split(ctx.plan,'test'))
    vocab=names(ctx.plan)
    killed=[]
    survivors=[]
    def attempt(name,fn,*args):
        # Only an explicit verifier rejection counts as a kill.
        try:fn(*args)
        except ValueError as exc:
            if type(exc) is not ValueError:raise
            killed.append(name)
        else:survivors.append(name)
    def cases(group,datum,fn,changes):
        fn(datum)
        for path,v in changes:
            obj=copy.deepcopy(datum)
            part=obj
            for u in path[:-1]:part=part[u]
            part[path[-1]]=v
            attempt(group+'/'+'.'.join(map(str,path)),fn,obj)
    from lock import selection
    locked=ctx.lock.copy()
    del locked['locked_ns']
    known=selection()
    cases('selection',locked,lambda z:match(z,known,'locked calibration'),[
        (('settings',str(s),k),999) for s in SEEDS for k in ('tau','gate_tau','mode')]+[
        (('validation',i,k),-123) for i in (0,4,5,11,17) for k in ('exact','support','admitted','tau','auc','ap','cross')]+[
        (('files',f'raw/gate{s}.f32'),'0'*64) for s in SEEDS])
    for s in SEEDS:
        cases('freeze/'+str(s),read('V'+str(s))['after'],lambda z:match(z,ctx.expected[s],'checksum'),
              [((k,),'0'*64) for k in ctx.expected[s]])
    from reference import verify_gate
    for s in SEEDS:
        dev=read('V'+str(s))
        cases('mlp/'+str(s),ctx.delta[s],lambda z:verify_gate(dev['rows'][:64],dev['fit']['gate'][:64],z),
              [(('weights',j),8.) for j in (0,1664,1792,1921)])
    test=[x for rows in zip(*(prose.generate(seed,8192,8000,s,pool,16) for s in prose.SUITES)) for x,m in rows]
    cells=read('D'+str(seed))['cells']
    for k in ctx.arms:
        c=next(z for z in cells if z['arm']==k and z['batch']==8)
        cases('serving/'+k,c,lambda r:check_stream(r,test,k,8),
              [(('peak',),1),(('cache',),0),(('aux',),-1),(('prefix',),'0'*64),(('stream',),''),
               (('warm',),'0'*64),(('reserved',),0),(('ops',),[]),(('ops',0,1),-1)])
        if k in ctx.readers:
            stream=bytes.fromhex(c['stream'])
            def verify_step(row):
                return step_check(row,seed,k,8,test,stream,ctx.delta[seed])
            cases('parity/'+k,c,verify_step,[(('bulk',),''),(('diffs',0),900),(('diffs',1),900),(('diffs',2),900),
                                          (('max_dense',),-1),(('evidence',0,'events'),[]),(('evidence',0,'dense'),'')])
            for i,kind in enumerate(('greedy','copy','action')):
                changed=bytearray(stream)
                changed[32*i]^=1
                attempt('parity/'+k+'/actual-'+kind,step_check,c,seed,k,8,test,changed,ctx.delta[seed])
    prefix='raw/serving_'+str(seed)
    power=json.loads(Path(prefix+'.power.json').read_bytes())
    tr=power['trace']
    times=[r[0] for r in tr]
    m=power['meters']['SPANCONF-32/8']
    cases('energy',m,lambda r:integrate(r,tr,times,8),[((k,),-1) for k in ('tokens','samples','joules',
        'seconds','nvml_avg_power_w','energy_tok_per_j','energy_j_per_tok','energy_wh_run')]+[(('intervals',0,1,0),0)])
    run=json.loads(Path(prefix+'.run.json').read_bytes())
    pre,free=map(int,Path(prefix+'.pre_mib').read_text().split(','))
    rel,rc,post=map(int,Path(prefix+'.post_mib').read_text().split())
    cases('worker',[run,int(Path(prefix+'.mem_kib').read_text()),pre,free,rel,rc,post],lambda z:resource(*z),
          [((0,'cleanup_bytes'),1),((0,'board_peak'),99999999999),((0,'lock'),''),((1,),0),((2,),6),((5,),1),((6,),6)])
    t=262144
    row=read(f'L{seed}-{t}')['cells'][0]['rows'][0]
    x,meta=next(generate(seed+580000,t,'one',pool,vocab))
    native=[e[:5] for e in row['checks']['FIFO-32']['events']]
    cases('attribution/events',native,lambda z:eventcheck(seed,x,z),
        [((0,0),-1),((1,0),native[0][0]),((0,1),''),((0,2),[9]),((0,4),99)])
    for k in ctx.readers:
        c=row['checks'][k]
        expected=evidence(seed,x,row,ctx.delta[seed])[k]
        cases('online/'+k,c,lambda z:parity(z,expected,k,t),[(('pin',),'0'*64),(('events',0,4),float('inf')),
            (('events',0,5),999),(('sparse',0,1),246),(('table',0,2),'Wrong'),(('table',0,4),255)])
        hist,tab,rd=parity(c,expected,k,t)
        truth=attribution(k,expected,meta['gold'],meta['target'],row['out'][k],hist,tab,rd)
        # Recompute metrics from the unchanged tape after corrupting one claim.
        for metric in ('exact','off','reject_off','true_evicted','rescued','hits','unlimited','queries','evictions'):
            bad=truth.copy()
            bad[metric]+=1
            attempt('attribution/'+k+'/'+metric,match,bad,attribution(k,expected,meta['gold'],meta['target'],
                    row['out'][k],hist,tab,rd),metric)
    stress=read('stress')[0]
    for kind,ev in probes(vocab):
        c=stress['probes'][kind]['SPANCONF-32']
        cases('adversary/'+kind,c,lambda z:intervention(z,ev,'SPANCONF-32'),[(('slots',32),-1),
             (('slots',-1),99),(('table',0,2),'Stale'),(('table',0,3),-5),(('table',0,4),99)])
    for item in stress['overflow']:
        n,k=item['n'],item['arm']
        x,facts=overflow(seed,n,vocab)
        cases('overflow/'+str(n)+'/'+k,item['forced'],lambda z:intervention(z,facts,k),
              [(('slots',-1),999),(('table',),[])])
        cases('overflow_text/'+str(n)+'/'+k,item['real'],lambda z:actual(seed,z,x,k),
              [(('pin',),'0'*64),(('events',0,4),float('inf')),(('table',),[])])
    x,_=next(challenges(seed,vocab))
    cases('overwrite',stress['pairs']['SPANCONF-32'][0],lambda z:actual(seed,z,x,'SPANCONF-32'),
          [(('pin',),''),(('last',),999),(('table',),[])])
    cell=read('G24017')['cells'][0]
    x,m=next(lengths.generate(seed,4096,4000,'one',pool))
    cases('archive',cell['cuts'][0],lambda z:cut(z,x,0,m,ctx.arms[1:]),[(('offset',),-1),
          (('inputs',0),''),(('outputs','SPANCONF-32',2),-1),(('outputs','FIFO-128',0),'')])
    check(not survivors and len(killed)==len(set(killed)),('semantic mutation failure',survivors))
    # The verifier compares canonical CSV bytes to reconstructed data. Use
    # individual field edits on representatives of every released family.
    files=('VALIDATION','VALIDATION_GATE','FIT','PR','SPLITS','FREEZE','SERVING','POOLED','PARITY','ONLINE','LONG','SCORES','OVERFLOW','OVERWRITE','PROBES',
           'GRIDS','ARCHIVE','G5','CUTS','WORKERS','WORKER_ENERGY','PREFILL','TIMING','HISTOGRAM','OCCUPANCY','LONG_SEEDS',
           'DEVICE_OPS','CONTINUITY','CPU_REFERENCE','DISTRACTORS','SUPPRESSION','DISJOINT','DECOMPOSITION')
    check(len(files)==len(set(files)) and set(files)=={x.stem for x in Path('.').glob('*.csv')},'mutation table inventory')
    for name in files:
        rows=records(name)
        pristine=csvbytes(rows)
        match(pristine,Path(name+'.csv').read_bytes(),name)
        original=rows[0].copy()
        for field in rows[0]:
            v=rows[0][field]
            rows[0][field]='0' if v!='0' else '1'
            attempt('csv/'+name+'/'+field,match,csvbytes(rows[:1]),csvbytes([original]),name)
            rows[0][field]=v
    inv=inventory()
    good=manifest(inv)
    verify_manifest(good,inv)
    lines=good.splitlines(True)
    for kind,bad in [('duplicate',good+lines[0]),('deleted',b''.join(lines[1:])),('path',good.replace(b'  ',b'  ../',1)),
                     ('digest',b'g'+good[1:]),('truncated',good[:-1]),('injected',good+b'0'*64+b'  fake\n'),
                     ('reordered',b''.join(reversed(lines)))]:
        attempt('SHA256SUMS/'+kind,verify_manifest,bad,inv)
    for path in ['nl5_spanconf.cu','PREREGISTRATION.json','LOCK.json','raw/D24017.gz',
                 'raw/L24017-131072.gz','raw/stress.gz','SERVING.csv','WORKERS.csv']:
        attempt('SHA256SUMS/'+path,verify_manifest,good,{**inv,path:'0'*64})
    check(not survivors and len(killed)==len(set(killed)),('mutation failure',survivors))
    check(len(killed)>=100,'insufficient negative controls')
    return dict(total=len(killed),killed=len(killed),survivors=survivors,
                families=dict(Counter(z.split('/')[0] for z in killed)),cases=killed)

def main():
    check(os.environ.get('CUDA_VISIBLE_DEVICES')=='','CPU only')
    record=sys.argv[1:]==['--record']
    if not record:seal()
    z=campaign()
    raw=encoded(z)
    if record:Path('MUTATIONS.json').write_bytes(raw)
    else:match(raw,Path('MUTATIONS.json').read_bytes(),'mutations')
    print(f"ASTRA42 mutations {z['killed']}/{z['total']} killed, 0 survivors, {hashlib.sha256(raw).hexdigest()}")

if __name__=='__main__':main()

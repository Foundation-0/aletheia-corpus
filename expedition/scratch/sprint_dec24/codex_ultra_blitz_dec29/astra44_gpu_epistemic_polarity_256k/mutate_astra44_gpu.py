"""CPU-only negative controls. Tamper in memory, leaving the sealed release intact."""
import os,sys,json,bisect,copy,ast,hashlib,operator
from pathlib import Path
if __name__=='__main__':os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path(__file__).resolve().parent))
from storage import check,read
from seal import inventory,manifest,verify_manifest,seal
from audit_long import check_epi,eventcheck
from audit_perf import check_stream,step_check,integrate,resource
from audit_clauses import validate_row
from audit_grid import control,cut
from replay import replay,emitted
from clauses import examples
from splits import pools
from policies import ARMS,EPI
from design import SEEDS,names,split,generate
from dataio import match,encoded,csvbytes,records
from context44 import Context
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
        (('settings',str(s),k),999) for s in SEEDS for k in ('tau','threshold','mode','kind')]+[
        (('settings',str(s),'probes',kind,k),-123) for s in SEEDS for kind in ('linear','mlp') for k in ('auc','threshold','epoch','retained')]+[
        (('files',f'raw/{k}{s}.f32'),'0'*64) for k in ('linear','mlp') for s in SEEDS])
    q,r=pools(ctx.plan)
    cases('splits',r,lambda z:match(z,json.loads(Path('SPLITS.json').read_bytes()),'split'),[
        (('sets',k,f,1),'0'*64) for k in q for f in ('prose','names','frames','cues')]+[(('excluded',0,j),'') for j in range(4)]+[(('excluded',1,0),'')])
    items=list(examples('ood',q['ood']))
    for s in SEEDS:
        cases('freeze/'+str(s),read('V'+str(s))['after'],lambda z:match(z,ctx.expected[s],'checksum'),
              [((k,),'0'*64) for k in ctx.expected[s]])
        for fired in (True,False):
            idx,row=next((i,r) for i,r in enumerate(read('ood'+str(s))['rows']) if r[6]!=None and (r[5]==1)==fired)
            x,m=items[idx]
            cases('clause/'+str(s)+'/'+str(idx),row,lambda z:validate_row(z,x,m,ctx.delta[s]),[
                ((0,),''),((1,),float('inf')),((2,),float('nan')),((4,0),'Invalidentity'),((4,1),[5]),((4,2),'MISSING'),
                ((5,),int(not fired)),((6,),-999 if fired else 999)])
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
    row=read(f'L{seed}-{t}')['cells'][0]['data'][0][0]
    x,meta=next(generate(seed+580000,t,'one',pool,vocab))
    cases('event',row['events'],lambda z:eventcheck(seed,x,z,False),
          [((0,0),-1),((1,0),row['events'][0][0]),((0,1),''),((0,2),[9]),((0,4),float('inf'))])
    ix=next(i for i,e in enumerate(row['events']) if e[3] and e[5]>=0)
    cases('memory',row,lambda z:check_epi(z,x,ctx.delta[seed]),[(('pin',),''),(('events',ix,5),999),
         (('events',ix,6),-1e9),(('events',ix,4),float('inf')),(('tape',),''),
         (('table',0,2),'Stale'),(('table',0,4),255),(('spans',EPI),'wrong')])
    cell=read('G24017')['cells'][0]
    x,m=next(lengths.generate(seed,4096,4000,'one',pool))
    cases('archive',cell['cuts'][0],lambda z:cut(z,x,0,m,ctx.arms[1:]),[(('offset',),-1),
          (('inputs',0),''),(('outputs','SPANCONF-32',2),-1),(('outputs',EPI,0),'')])
    check(not survivors and len(killed)==len(set(killed)),('semantic mutation failure',survivors))
    # The verifier compares canonical CSV bytes to reconstructed data. Use
    # individual field edits on representatives of every released family.
    files=sorted(p.stem for p in Path('.').glob('*.csv'))
    check(len(files)>=20,'table count')
    check(len(files)==len(set(files)) and set(files)=={x.stem for x in Path('.').glob('*.csv')},'mutation table inventory')
    for name in files:
        rows=records(name)
        pristine=csvbytes(rows)
        match(pristine,Path(name+'.csv').read_bytes(),name)
        if not rows:continue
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
    for path in ['nl5_epigate.cu','PREREGISTRATION.json','LOCK.json','raw/D24017.gz',
                 'raw/L24017-131072.gz','raw/ood24017.gz','SERVING.csv','WORKERS.csv']:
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
    print(f"ASTRA44 mutations {z['killed']}/{z['total']} killed, 0 survivors, {hashlib.sha256(raw).hexdigest()}")

if __name__=='__main__':main()

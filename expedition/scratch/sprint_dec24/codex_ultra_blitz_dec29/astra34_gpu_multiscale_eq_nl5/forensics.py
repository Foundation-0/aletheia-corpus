"""Check original 32-byte tapes and all historical pins, also replay the dev split."""
import csv,gzip
from decimal import Decimal as D
from pathlib import Path
from types import SimpleNamespace
import evidence as ev
from evidence import read,sha,pin,check,SEEDS,BATCHES
import prose,devset

ARCHIVE=Path('../astra32_gpu_eq_window_nl4')
MODES=['baseline','workspace','fp32_head','fp32_mix','fp32_down','no_reduction','no_splitk',
       'split_down','split_down_qkv','split_qkv_no_reduction']
FIX=MODES[-1]

def develop(plan,dev,t):
    check([r['seed'] for r in dev['runs']]==SEEDS,'dev seeds')
    pool=prose.pool(gzip.decompress(Path('validation.utf8.gz').read_bytes()))
    devset.random=SimpleNamespace(Random=ev.DiscreteRandom)
    candidates=['dil','conv','unit','contrast']
    totals={k:[0,0] for k in candidates}
    for r in dev['runs']:
        s=r['seed']
        check(r['source']==dict(core=plan['cores']['C'+str(s)]['final'],heads={}) and
              r['pin']==plan['training_pins'][str(s)]['corpus'],'dev weights')
        check(r['prompt_sha']==sha(b''.join(x for x,_ in devset.rows(s,pool))),'dev generator')
        check(list(r['flags'])==list(r['info'])==['nl4',*candidates],'development coverage')
        for k,masks in r['flags'].items():
            info=r['info'][k]
            check(len(masks)==768 and all(len(v)==4 and set(v)<=set('01') for v in masks),'dev outcomes')
            check(info['draws']==plan['training_pins'][str(s)]['draws'] and
                  info['params']==dict(nl4=22825,dil=23369).get(k,19689),'dev budget')
            wins=masks.count('1111')
            hits=sum(v.count('1') for v in masks)
            queries=sum(v[-1]=='1' for v in masks)
            if k in totals:
                totals[k][0]+=wins
                totals[k][1]+=hits
            t['DEVELOPMENT'].append(dict(seed=s,mode=k,params=info['params'],episodes=wins,
                 writes=hits-queries,queries=queries,commits=hits,sha256=info['final'],prompts=r['prompt_sha']))
    check(plan['development']==totals and plan['router']['family']==max(candidates,key=totals.get),'dev choice')

def byte_checks(c,historical,baseline):
    b=c['batch']
    u=bytes.fromhex(c['online'])
    v=bytes.fromhex(c['bulk'])
    x=bytes.fromhex(historical['stream'])
    y=bytes.fromhex(historical['bulk'])
    check(len(u)==len(v)==b*32 and len(x)==len(y)==b*96 and c['prefix']==historical['prefix'],'diagnostic tapes')
    copies=0
    differences=[]
    for i in range(b):
        j=i*96
        check(x[j+32:j+96]==y[j+32:j+96],'archive control')
        for k in range(32):
            token=x[j+32+k]
            a,d=u[i*32+k],v[i*32+k]
            if baseline:
                check((a,d)==(x[j+k],y[j+k]),'baseline replay')
            if token:
                check(a==d==token,'forced token')
                copies+=1
            if a!=d:
                differences.append([i,k,a,d])
    check(copies==c['copies'] and differences==c['diffs'],'diagnostic differences')
    check(0<=c['max_dense']<=c['max_abs'] and (not differences or c['max_dense']>0),'diagnostic delta')
    return differences

def pin_checks(c,rows):
    check(len(c['pinned'])==len(rows),'pinned cardinality')
    for (i,j,a,b,d),row in zip(c['pinned'],rows):
        check((i,j)==(int(row['row']),int(row['step'])) and 0<=d<=c['max_dense'] and
              bytes.fromhex(c['online'])[i*32+j]==a and bytes.fromhex(c['bulk'])[i*32+j]==b,'pinned pair')

def replay(plan,t):
    for h,f in (x.split('  ') for x in Path('DEVELOPMENT.sha256').read_text().splitlines()):
        check(pin(f)==h,'dev source')
    inputs=plan['diagnostic_inputs']
    check(set(inputs)=={f'diag/{m}.json' for m in [*MODES,'dev']},'diagnostic coverage')
    start=read('raw/W24017.1.run.json')['sealed']
    times=[]
    for path,h in inputs.items():
        check(pin(path)==h,'pilot seal')
        r=read(path)
        pre,post=[int(Path(path).with_suffix(s).read_text()) for s in ('.pre','.post')]
        check(r['cleanup']==0 and 0<=pre<50 and 0<=post<50,'pilot cleanup')
        check(r['started']<r['ended']<start,'pilot chronology')
        times.append((r['started'],r['ended']))
        t['PILOTS'].append(dict(mode=Path(path).stem,started=r['started'],ended=r['ended'],pre_mib=pre,
                               allocated=r['cleanup'],post_mib=post,peak_bytes=r.get('peak',''),sha256=h))
    times.sort()
    check(all(x[1]<y[0] for x,y in zip(times,times[1:])),'pilot overlap')
    develop(plan,read('diag/dev.json'),t)
    with Path('reference/ASTRA32_DIFFERENCES.csv').open(newline='') as f:
        pins=list(csv.DictReader(f))
    check(len(pins)==17 and all(r['field']=='greedy' and r['batch']=='128' and r['after_copy']=='1' and
          all(r[k]=='0' for k in ('online_action','bulk_action','online_copy','bulk_copy')) for r in pins),'historical rows')
    orig={s:ARCHIVE/f'raw/D{s}.json' for s in SEEDS}
    old={s:{c['batch']:c for c in read(f)['cells'] if c['arm']=='C+G-NL4'} for s,f in orig.items()}
    pool=prose.pool(gzip.decompress(Path('test.utf8.gz').read_bytes()))
    for s in SEEDS:
        seqs=[prose.generate(s,8192,8000,k,pool,16) for k in prose.SUITES]
        raw=[x for row in zip(*seqs) for x,_ in row]
        check(all(sha(b''.join(raw[:b]))==old[s][b]['prefix'] for b in BATCHES),'historical prefix')
        check(all(sha(raw[int(r['row'])])==r['prompt'] for r in pins if int(r['seed'])==s),'historical pin')
    for mode in MODES:
        diag=read(f'diag/{mode}.json')
        check(diag['mode']==mode and diag['guard'] and not diag['tf32'] and
              diag['workspace']==(':4096:8' if mode=='workspace' else None) and
              diag['reduced']==(mode not in ('no_reduction','no_splitk',FIX)) and
              diag.get('splitk',True)==(mode!='no_splitk'),'pilot flags')
        check([r['seed'] for r in diag['runs']]==SEEDS,'diagnostic seeds')
        for run in diag['runs']:
            seed=run['seed']
            rows=[r for r in pins if int(r['seed'])==seed]
            check(run['archive']==pin(orig[seed]) and run['source']==plan['cores']['C'+str(seed)]['final'],'pilot source')
            check([c['batch'] for c in run['cells']]==BATCHES,'diagnostic batches')
            for name,detail in run['probe'].items():
                t['SHAPE_PROBES'].append(dict(seed=seed,mode=mode,op=name,**{
                     key+'_'+suffix:val[i] for key,val in detail.items() for i,suffix in enumerate(['changed','max'])}))
            if run['probe']:
                changes=[k for k,v in run['probe'].items() if v['same_bulk'][0]]
                if mode=='baseline':
                    check(changes[0]=='layers.0.down' and run['probe'][changes[0]]['input64'][0]==0,'first op')
                elif mode=='split_down_qkv':
                    check(not changes,'tiled affine alignment')
                else:
                    check(changes and all(k.endswith('.qkv') for k in changes),'residual op')
            for c in run['cells']:
                b=c['batch']
                diffs=byte_checks(c,old[seed][b],mode=='baseline')
                pin_checks(c,rows if b==128 else [])
                if mode=='baseline':
                    expected=[[int(r[k]) for k in ['row','step','online','bulk']] for r in rows] if b==128 else []
                    check(diffs==expected,'17 witnesses')
                for i,j,a,v,d in c['pinned']:
                    t['PIN_REPLAY'].append(dict(mode=mode,seed=seed,row=i,step=j,online=a,bulk=v,max_abs=d))
                if mode=='split_down' and b==128:
                    check(len(c['interventions'])==len(rows),'down pin coverage')
                    for e,r in zip(c['interventions'],rows):
                        check((e['row'],e['step'])==(int(r['row']),int(r['step'])) and
                              e['default64']==e['default_bulk'] and e['default64'][0]>0 and e['selected_bulk']==[0,0],'first down')
                        t['PIN_AFFINE'].append(dict(seed=seed,row=e['row'],step=e['step'],prompt=r['prompt'],
                              changed_vs64=e['default64'][0],changed_vs_bulk=e['default_bulk'][0],
                              max_abs=e['default_bulk'][1],tiled_vs_bulk=e['selected_bulk'][0]))
                t['DIAGNOSTIC_CELLS'].append(dict(mode=mode,seed=seed,batch=b,positions=b*32,
                       copies=c['copies'],max_abs=c['max_abs'],max_dense=c['max_dense'],mismatches=len(diffs)))
        cells=[r for r in t['DIAGNOSTIC_CELLS'] if r['mode']==mode]
        witnesses=[r for r in t['PIN_REPLAY'] if r['mode']==mode]
        t['DIAGNOSTICS'].append(dict(mode=mode,positions=sum(r['positions'] for r in cells),
             max_abs=max(r['max_abs'] for r in cells),max_dense=max(r['max_dense'] for r in cells),
             max_B128=max(r['max_abs'] for r in cells if r['batch']==128),
             max_pinned=max(r['max_abs'] for r in witnesses),
             pinned_diffs=sum(r['online']!=r['bulk'] for r in witnesses),
             mismatches=sum(r['mismatches'] for r in cells)))

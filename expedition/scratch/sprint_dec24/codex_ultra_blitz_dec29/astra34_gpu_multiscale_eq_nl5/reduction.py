"""Create the evidence tables and compute decisions using integers or Decimal."""
from collections import Counter,defaultdict
import csv
from decimal import Decimal as D
import hashlib
import io
import json
from pathlib import Path

import evidence as ev
from evidence import check,SEEDS,TRAIN,DEPLOY,ARMS,BATCHES,LENGTHS,MODES,MIB
import prose
import replay
import compare
import forensics


def serialize(obj):
    return (json.dumps(obj,allow_nan=False,indent=2,sort_keys=True)+'\n').encode()


def csvdata(rows):
    out=io.StringIO()
    keys=dict.fromkeys(k for row in rows for k in row)
    w=csv.DictWriter(out,fieldnames=list(keys),lineterminator='\n')
    w.writeheader()
    for row in rows:
        w.writerow({k:(format(v,'.18g') if isinstance(v,D) else v) for k,v in row.items()})
    return out.getvalue().encode()


def train_rows(tables,w,j,wm,jm):
    for key,records,steps,m in [('wiki',w['arms'],128,wm),('router',j['heads'],1024,jm)]:
        for arm,r in records.items():
            tables['TRAIN'].append(dict(task=key,seed=w['seed'],arm=arm,steps=steps,
                   B=1 if key=='wiki' else 128,T=8192 if key=='wiki' else 'variable',
                   unit='bytes' if key=='wiki' else 'word tags',params=r['params'],
                   ms_step=1000*m[arm]['seconds']/steps,peak_bytes=r['peak'],peak_mib=D(r['peak'])/MIB,
                   last_loss=r['losses'][-1],digest=r['final'],**m[arm]))


def pooled(tables):
    for src,dst in [('NL_RETRIEVAL','NL_POOLED'),('ABLATIONS','ABLATIONS_POOLED')]:
        groups=defaultdict(Counter)
        for r in tables[src]:
            key=r['T'],r['distance'],r['suite'],r['arm']
            groups[key].update({k:v for k,v in r.items() if k not in ('T','seed','distance','suite','arm')})
        for (t,d,suite,arm),c in groups.items():
            check(c['total']==768 and c['pairs']==384,'pool size')
            tables[dst].append(dict(T=t,distance=d,suite=suite,arm=arm,accuracy=D(c['correct'])/768,**c))
    for b in BATCHES:
        for arm in ARMS:
            rows=[r for r in tables['DECODE'] if r['batch']==b and r['arm']==arm and not r['oom']]
            if len(rows)!=3:
                continue
            m=ev.stats(*(sum(r[k] for r in rows) for k in ('ns','twice_mw_ns','tokens')))
            peak=D(sum(r['peak_bytes'] for r in rows))/3/MIB
            tables['DECODE_POOLED'].append(dict(batch=b,T=8192,arm=arm,peak_mib=peak,
                   ms_batch=1000*m['seconds']*b/m['tokens'],**m))
        for s in SEEDS:
            cells={v['arm']:v for v in tables['DECODE'] if v['seed']==s and v['batch']==b and not v['oom']}
            if DEPLOY in cells and 'C' in cells:
                c,g=cells['C'],cells[DEPLOY]
                delta=g['ms_batch']-c['ms_batch']
                tables['OVERHEAD'].append(dict(seed=s,B=b,T=8192,core_ms_batch=c['ms_batch'],
                    augmented_ms_batch=g['ms_batch'],extra_us_batch=1000*delta,extra_us_token=1000*delta/b,
                    extra_peak_bytes=g['peak_bytes']-c['peak_bytes'],graph_bytes=g['graph_bytes']))


def collect():
    p,raw=ev.plan_and_text()
    pool=prose.pool(raw)
    tables=defaultdict(list)
    forensics.replay(p,tables)
    pin=[hashlib.sha256(),hashlib.sha256()]
    templates=defaultdict(Counter)
    for seed in SEEDS:
        w,wm=ev.worker('W'+str(seed),tables)
        j,jm=ev.worker('J'+str(seed),tables)
        windows=ev.inputs(w,j,p,raw)
        tables['PARITY'].append(ev.paired(w,j,p))
        train_rows(tables,w,j,wm,jm)
        e,_=ev.worker('E'+str(seed),tables)
        wiki,phase=replay.evaluation(e,j,p,windows)
        tables['WIKITEXT'].append(wiki)
        tables['PHASE'].append(phase)
        n,_=ev.worker('N'+str(seed),tables)
        service=replay.language(n,j,p,pool,tables,pin,templates)
        d,dm=ev.worker('D'+str(seed),tables)
        replay.serving(d,j,p,dm,service,tables)
        compare.size_effect(d,tables)
        del n,service
    check(pin[0].hexdigest()==p['nl']['corpus_sha256'] and pin[1].hexdigest()==p['short_sha256'],'preflight whole prompt digest')
    for (voice,fmt),c in sorted(templates.items()):
        tables['PHRASINGS'].append(dict(order=voice,template=fmt,**c,
            other_error=c['total']-c['correct']-c['reversed_roles']-c['absent']))
    check(sum(r['total'] for r in tables['PHRASINGS'])==11520*16,'edge coverage')
    tables['WORKERS'].sort(key=lambda x:x['started'])
    check(len({ev.read(f)['sealed'] for f in Path('raw').glob('*.run.json')})==1,'common seal time')
    check(all(a['ended']<b['started'] for a,b in zip(tables['WORKERS'],tables['WORKERS'][1:])),'overlap')
    check(max(r['ended'] for r in tables['WORKERS'] if r['name'][0]=='J')<
          min(r['started'] for r in tables['WORKERS'] if r['name'][0] in 'END'),'fit before test')
    pooled(tables)
    compare.history(tables)
    scores={(r['T'],r['suite'],r['arm']):r['correct'] for r in tables['NL_POOLED']}
    for n,_ in LENGTHS:
        for suite in prose.SUITES:
            primary=scores[n,suite,DEPLOY]
            for control in MODES[1:]:
                pairs=[r for r in tables['PAIRED'] if (r['T'],r['suite'],r['control'])==(n,suite,control)]
                c={k:sum(r[k] for r in pairs) for k in ('both','nl5_only','control_only','neither')}
                delta=primary-scores[n,suite,control]
                check(len(pairs)==3 and sum(c.values())==768 and primary==c['both']+c['nl5_only']
                      and delta==c['nl5_only']-c['control_only'],'paired outcomes')
                tables['DELTAS'].append(dict(T=n,suite=suite,control=control,nl5=primary,
                    comparator=primary-delta,delta_hits=delta,total=768,delta_pp=D(100)*delta/768,**c))
    return tables


def win(g,a):
    return (not g.get('oom') and not a.get('oom') and
            g['ns']*a['tokens']<a['ns']*g['tokens'] and
            g['peak_bytes']<a['peak_bytes'] and
            g['twice_mw_ns']*a['tokens']<a['twice_mw_ns']*g['tokens'])


def quality(g,a,c,null):
    return g>=692 and g-a>=576 and g-c>=576 and null<=76


def temporal(first,stale):
    return 100*first<=15*768 and 100*stale>=85*768


def context(g,isolated):
    return 10*(g-isolated)>=768


def superior(g,control):
    return g>control


def feature_margin(g,combined):
    return g>combined


def vs_window(overall_delta,multihop_delta):
    return overall_delta>=0 or multihop_delta>0


def unified(w,phase):
    return (w[DEPLOY]<w['A'] and abs(w[DEPLOY]-w['C'])<=D('0.005') and
            w['false_overrides']==0 and phase[DEPLOY]==256 and phase['A']==0)


def decide(t):
    result=decisions(t,(4096,8192))
    short=decisions(t,(2048,4096))
    result['additional_grid']={k:short[k] for k in ('retrieval','causal_exact','ablations','total_correct','totals','multihop','cells','first_stale')}
    result['additional_grid'].update({k:short['gates'][k] for k in ('G2','G5')})
    return result

def decisions(t,grid_lengths):
    w={(r['seed'],r['arm']):r for r in t['TRAIN'] if r['task']=='wiki'}
    p={r['seed']:r for r in t['PARITY']}
    g1=[win(w[s,'C-selckpt'],w[s,'A']) and p[s]['max_abs_loss']==0 and p[s]['C']==p[s]['selective']
        for s in SEEDS]
    rows={(r['T'],r['suite'],r['arm']):r for r in t['NL_POOLED']}
    expected={(n,s,a) for n,_ in LENGTHS for s in prose.SUITES
              for a in [*ARMS,*MODES[1:],'shuffle','first']}
    check(len(rows)==len(t['NL_POOLED']) and set(rows)==expected and all(v['total']==768 and 0<=v['correct']<=768 for v in rows.values()),'pooled grid')
    g2={}
    g5={}
    totals=Counter()
    multi=Counter()
    grid={}
    for n in grid_lengths:
        for suite in prose.SUITES:
            key=f'{n}/{suite}'
            counts={a:rows[n,suite,a]['correct'] for a in [*ARMS,*MODES[1:],'shuffle','first']}
            totals.update(counts)
            grid[key]=counts
            g=counts[DEPLOY]
            g2[key]=(quality(g,counts['A'],counts['C'],counts['shuffle']) and counts['A']==counts['C']==0)
            g5['bare/'+key]=superior(g,counts['bare'])
            if suite in ('two','three','passive'):
                g5['isolated/'+key]=context(g,counts['isolated'])
            if suite in ('two','three'):
                multi.update(counts)
            if suite=='overwrite':
                g5['first/'+key]=temporal(counts['first'],rows[n,suite,'first']['stale'])
    g5['combined/overall']=feature_margin(totals[DEPLOY],totals['combined'])
    g5['window/overall_or_multihop']=vs_window(totals[DEPLOY]-totals['window'],multi[DEPLOY]-multi['window'])
    for ctrl in ('nl4','matched'):
        g5[ctrl+'/overall']=superior(totals[DEPLOY],totals[ctrl])
    relevant=[r for r in t['CAUSAL'] if r['T'] in grid_lengths]
    cuts=sum(r['exact'] for r in relevant)
    g3=[unified(wiki,ph) for wiki,ph in zip(t['WIKITEXT'],t['PHASE'])]
    d={(r['seed'],r['batch'],r['arm']):r for r in t['DECODE']}
    g4={str(b):sum(win(d[s,b,DEPLOY],d[s,b,'A']) for s in SEEDS) for b in BATCHES}
    mismatch={field:sum(r[field] for r in d.values() if r['arm']==DEPLOY and not r['oom'])
              for field in ('initial_copy_mismatch','greedy_mismatch','copy_mismatch','action_mismatch')}
    mismatch['probes']=sum(r['mismatches'] for r in t['ONLINE'])
    mismatch['cross_batch']=sum(r['divergent_rows'] for r in t['BATCH_STABILITY'])
    online=(sum(mismatch.values())==0 and len(t['ONLINE'])==3 and
            len(t['BATCH_STABILITY'])==12 and sum(r['shared'] for r in t['BATCH_STABILITY'])==315 and
            all(not d[s,b,DEPLOY]['oom'] for s in SEEDS for b in BATCHES))
    gates=dict(G1=all(g1),G2=all(g2.values()) and cuts==len(relevant)==240,
               G3=len(g3)==3 and all(g3),G4=all(g4[str(b)]==3 for b in BATCHES[1:]) and online,
               G5=len(g5)==22 and all(g5.values()))
    return dict(gates=gates,training=g1,retrieval=g2,causal_exact=cuts,unified=g3,
                serving_wins=g4,online_mismatches=mismatch,ablations=g5,
                total_correct=totals[DEPLOY],totals=dict(totals),multihop=dict(multi),cells=grid,
                first_stale={str(n):rows[n,'overwrite','first']['stale'] for n in grid_lengths})


def csv_decisions():
    """Second path from the released table fields, excluding all rounded rate columns."""
    tables={}
    for name in ['TRAIN','PARITY','NL_POOLED','WIKITEXT','PHASE','CAUSAL','DECODE','ONLINE','BATCH_STABILITY']:
        rows=[]
        with open(name+'.csv',newline='') as f:
            for r in csv.DictReader(f):
                for k in ('seed','batch','ns','twice_mw_ns','tokens','peak_bytes','T','correct','stale','total','exact',
                          'initial_copy_mismatch','greedy_mismatch','copy_mismatch','action_mismatch',
                          'false_overrides','mismatches','divergent_rows','shared'):
                    if k in r and r[k] and r[k]!='variable':
                        r[k]=int(r[k])
                if name=='PARITY':
                    r['max_abs_loss']=D(r['max_abs_loss'])
                if name in ('PHASE','WIKITEXT'):
                    for k in ARMS:
                        r[k]=D(r[k]) if name=='WIKITEXT' else int(r[k])
                if name=='CAUSAL':
                    valid=all(r[k+'_sha']==r[k+'_alt_sha'] and D(r[k+'_max_abs'])==0 for k in ['dense','graph'])
                    check(valid==bool(r['exact']),'CSV cut')
                rows.append(r)
        tables[name]=rows
    return tables

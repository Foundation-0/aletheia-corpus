"""CPU only, stdlib. Reconstruct the decision from raw per-file trajectories."""
import ast
from fractions import Fraction as Q
import json
import math
from pathlib import Path
import random
import statistics
import sys
import hashlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from inventory import check, digest, save, WEIGHTS, TOKENIZER, REV
import algebra as alg

ARMS = ['schur','pact','shuffle','confidence','ten','cache','refresh','clean','clean_shuffle']
REPAIR = ['schur','cache','refresh']
SWAPS = {78:576,157:577,213:578}
FILES = ['gpu.py','monitor.py','inventory.py','run_schurdiff_s1.sh','PROTOCOL.md','inventory.json','freeze.sha256',
         'fit.safetensors','development.json','results.json','telemetry.json','run.log','repair/port.py',
         'repair/build.py','repair/run.sh','repair/gpu.py','repair/inputs.sha256','repair/results.json',
         'repair/telemetry.json','repair/run.log','algebra.py','audit.py','verify_schurdiff_s1.sh']
REPLAY = 'replay_schurdiff_s1.json'


def read(name):
    return json.loads(Path(name).read_text())


def data_check(rows):
    check(len(rows)==585 and len(set(r['path'] for r in rows))==585,'unique files')
    check(rows==sorted(rows,key=lambda r: hashlib.sha256(r['path'].encode()).digest()),'path order')
    check(all(len(r['prefix'])==128 and len(r['target'])==65 and r['n']>=256 for r in rows),'canvas')
    check(len({tuple(r['target']) for r in rows})==585,'targets')
    labels = {tuple(rows[i]['target']):i for i in range(320,576)}
    cross = {}
    for i,r in enumerate(rows):
        if 320<=i<576:
            continue
        found = [labels[s] for j in range(64) if (s:=tuple(r['prefix'][j:j+65])) in labels]
        if found:
            cross[str(i)] = found
    check({int(i) for i in cross if int(i)<256}==set(SWAPS),'fit overlap')
    check(not any(str(i) in cross for i in SWAPS.values()),'replacement leakage')
    check(not ({tuple(rows[i]['prefix']) for i in [*range(256),*SWAPS.values()]} &
               {tuple(r['prefix']) for r in rows[320:576]}),'prefix collision')
    return cross


def fit_check(d):
    check(d['seed']==328 and (d['weights'],d['tokenizer'],d['rev'])==(WEIGHTS,TOKENIZER,REV),'pins')
    check('RTX 3080' in d['gpu'],'device')
    for name in ['clean','schur']:
        t = d['training'][name]
        check(t['order']==[SWAPS.get(i,i) if name=='clean' else i for i in range(256)],'fit split')
        check(len(t['loss'])==200 and all(math.isfinite(x) and x>0 for x in t['loss']),'fit steps')
        check(0<t['flips']<65536 and math.isfinite(t['a']+t['b']),'flip data')
    check(len(d['cache_check'])==104,'dev cache')
    check([l['layer'] for l in d['diagnostics']['layers']]==list(range(24)),'layers')
    alg.fixture(d['diagnostics']['fixture'])


def hardware(t,d):
    samples = t['samples']
    check(t['watch'] & 8 and t['rc']==0 and not t['faults'],'events')
    check(0<t['seconds']<=t['total_seconds']<=840 and t['post_mib']<50,'time and post')
    check(d['exit_allocated']==0 and 0<d['peak']<=d['reserved']<=7680*2**20,'allocation')
    check(samples[0][1]<=60 and len(samples)>=t['seconds']*19,'sampling')
    check(all(0<c and 0<=m<=7680*2**20 and not bits&0xc8 and rc==10 for _,c,m,bits,rc in samples),'telemetry')
    gaps = [b[0]-a[0] for a,b in zip(samples,samples[1:])]
    check(min(gaps)>0 and samples[-1][0]>=t['seconds']-.1,'clock')
    paused,start,count = 0.,None,0
    for ts,temp,*_ in samples:
        if temp>=78 and start is None:
            start = ts
            count += 1
        if temp<=75 and start is not None:
            paused += ts-start
            start = None
    if start is not None:
        paused += t['seconds']-start
    return dict(samples=len(samples),max_gap=max(gaps),start=samples[0][1],max_c=max(s[1] for s in samples),
                pause_s=paused,pauses=count,peak_mib=max(s[2] for s in samples)/2**20,wall=t['total_seconds'],
                peak_allocated=d['peak'],reserved=d['reserved'],post=t['post_mib'])


def paired(x,y):
    delta = [a-b for a,b in zip(x,y)]
    w,l = sum(v>0 for v in delta),sum(v<0 for v in delta)
    p = alg.tail(w,w+l)
    # Independent exact recurrence from the other end of the binomial.
    term,acc = 1,1
    for j in range(l):
        term = term*(w+l-j)//(j+1)
        acc += term
    check(p==Q(acc,2**(w+l)),'tail recurrence')
    return dict(w=w,l=l,t=256-w-l,delta=sum(delta),p=str(p))


def summarize(d,rows,repair=False):
    arms = REPAIR if repair else ARMS
    rng = random.Random(328)
    order = random.Random(328).sample(range(320,576),256) if repair else rng.sample(range(320,576),256)
    check(len(d['batches'])==64,'batch count')
    scores = {a:{} for a in arms}
    for i,b in enumerate(d['batches']):
        check(b['group']==order[i*4:i*4+4] and b['order']==rng.sample(arms,len(arms)),'batch order')
        check(set(b['arms'])==set(arms),'controls')
        if repair:
            check(b['drift']==[[0.,0.,0.]]*8,'exact cache drift')
            for key in ('picks','pred'):
                check(b['arms']['cache'][key]==b['arms']['schur'][key],'cache identity')
        for a,s in b['arms'].items():
            check(len(s['picks'])==len(s['pred'])==4,'B=4')
            check(0<s['selector_ms']<=s['ns']/1e6 and type(s['ns']) is int,'timing')
            for j,num in enumerate(b['group']):
                check(sorted(s['picks'][j])==list(range(65)),'open permutation')
                y = s['pred'][j]
                check(len(y)==65 and all(type(v) is int and 0<=v<151936 for v in y),'predictions')
                count = sum(a==b for a,b in zip(y,rows[num]['target']))
                if not repair:
                    check(count==s['correct'][j],'ID count')
                scores[a][num] = count
    totals = {}
    for a in arms:
        stats = [b['arms'][a] for b in d['batches']]
        scores[a] = [scores[a][i] for i in range(320,576)]
        ns = [s['ns'] for s in stats]
        totals[a] = dict(ids=sum(scores[a]),ns=sum(ns),median_ns=statistics.median(ns),
                         selector_ms=sum(s['selector_ms'] for s in stats),
                         files_exact=scores[a].count(65))
    return totals,scores


def comparisons(t,s,clean=False):
    name = 'clean' if clean else 'schur'
    controls = ['pact','clean_shuffle' if clean else 'shuffle','confidence','ten']
    tests = [paired(s[name],s[k]) for k in controls]
    adjusted = alg.holm([Q(v['p']) for v in tests[:2]]+[Q(1)]*4)
    for v,p in zip(tests[:2],adjusted):
        v['holm'] = str(p)
    gates = {k+'_lift':v['delta']*100>=2*256*65 for k,v in zip(controls[:3],tests[:3])}
    gates.update(match10=tests[-1]['delta']>=0,wall=100*t[name]['ns']<=85*t['ten']['ns'],
                 selector=t[name]['selector_ms']*1e7<=t[name]['ns'],
                 paired=all(p<Q(1,100) for p in adjusted[:2]))
    return dict(tests=dict(zip(controls,tests)),holm=list(map(str,adjusted)),gates=gates)


def build(rows,d,t,r,u):
    cross = data_check(rows)
    fit_check(d)
    check(r['fit_sha']==d['fit_sha']==digest('fit.safetensors'),'frozen head')
    check(r['dev']==[[0.,0.,0.]]*8,'repair dev')
    hw = [hardware(t,d),hardware(u,r)]
    check(sum(v['wall'] for v in hw)<=840,'joint runtime')
    totals,scores = summarize(d,rows)
    extra,extra_scores = summarize(r,rows,True)
    for b,c in zip(d['batches'],r['batches']):
        for k in ['pred','picks']:
            check(b['arms']['schur'][k]==c['arms']['schur'][k],'frozen reference')
    main,clean = comparisons(totals,scores),comparisons(totals,scores,True)
    gates = dict(**main['gates'],leak_free=not any(int(i)<256 for i in cross),
                 initial_cache_exact=all(row==[0.,0.,0.] for row in d['cache_check']))
    verdict = 'STAGE1_PASS -> READY_FOR_HF_H200_STAGE2 ($16.50 ceiling)' if all(gates.values()) else 'STAGE1_FAIL'
    return dict(verdict=verdict,gates=gates,main=main,clean=clean,hardware=hw,cross=cross,totals=totals,repair=extra,
                cache_max=list(map(max,zip(*d['cache_check']))),scores=scores,repair_scores=extra_scores)


def faults(rows,d,t,r,u):
    caught = []
    def reject(label,fn):
        try:
            fn()
        except ValueError:
            caught.append(label)
        else:
            raise RuntimeError('undetected '+label)

    def plant(label,fn,obj,k,new):
        old = obj[k]
        try:
            obj[k] = new
            reject(label,fn)
        finally:
            obj[k] = old

    # Mutate executable math, not its digest. Exercise the independent oracles.
    source = Path('algebra.py').read_text()
    for label,old,new,fn in [
        ('positive update','x-scale**2','x+scale**2','d4'),
        ('wrong denominator','/p for j','/(p+1) for j','d4'),
        ('D4 scale','d,k,1-(b/a)**2,b/a','d,k,1-(b/a)**2,b','d4'),
        ('wrong loading','lam = Q(1,10)','lam = Q(1,9)','rational65'),
        ('stale Gram','pivot,c = update','pivot,unused = update','rational65'),
        ('D7 independent','joint = [Q(1,2),Q(0),Q(0),Q(1,2)]','joint = [Q(1,4)]*4','d7'),
        ('tail off by one','range(w,n+1)','range(w+1,n+1)','stats_checks'),
        ('Holm order','key=p.__getitem__','key=p.__getitem__,reverse=True','stats_checks'),
        ('Holm factor','len(p)-j','len(p)-j-1','stats_checks'),
        ('Holm monotonicity','max(prev,','max(0,','stats_checks')]:
        check(source.count(old)==1,'mutation anchor '+label)
        scope = {}
        exec(compile(source.replace(old,new),'mutant','exec'),scope)
        def run():
            value = scope[fn]()
            if fn=='rational65':
                check(value['pivots'][0]=='11/10','locked loading')
        reject(label,run)
    for label,obj,key,new in [
        ('seed',d,'seed',329),('weights',d,'weights','x'),('split',d['training']['schur']['order'],1,321),
        ('clean replacement',d['training']['clean']['order'],78,78),('step count',d['training']['schur'],'loss',[1]),
        ('diagonal',d['diagnostics']['fixture']['diag'][1],2,-5),('Gram',d['diagnostics']['fixture']['gram'][1],2,5),
        ('pivot',d['diagnostics']['fixture']['indices'],0,65),('spacing',d['diagnostics']['fixture']['pact'],1,65)]:
        plant(label,lambda:fit_check(d),obj,key,new)
    for label,obj,key,new in [
        ('Xid mask',t,'watch',0),('Xid event',t['samples'][1],4,0),('throttle',t['samples'][1],3,0xc8),
        ('start temp',t['samples'][0],1,61),('VRAM',t['samples'][1],2,7680*2**20+1),
        ('timeout',t,'total_seconds',841),('residue',t,'post_mib',50),('leak',d,'exit_allocated',1),
        ('worker status',t,'rc',1)]:
        plant(label,lambda:hardware(t,d),obj,key,new)
    first = d['batches'][0]
    arm = first['arms']['schur']
    for label,obj,key,new in [
        ('test ID',first['group'],0,0),('missing control',first,'arms',{'schur':arm}),
        ('token range',arm['pred'][0],1,151936),('repeat site',arm['picks'][0],0,arm['picks'][0][1]),
        ('count',arm['correct'],0,99),('elapsed',arm,'ns',0),('selector timing',arm,'selector_ms',-1)]:
        plant(label,lambda:summarize(d,rows),obj,key,new)
    plant('logit drift',lambda:summarize(r,rows,True),r['batches'][0]['drift'][0],2,1e-20)
    plant('target collision',lambda:data_check(rows),rows[320],'target',rows[0]['target'])
    # Threshold edge tests use integer ID counts and nanoseconds.
    def boundaries():
        scores = {a:[0]*256 for a in ['pact','shuffle','confidence','ten']}
        scores['schur'] = [2]*77+[1]*179
        metrics = {'schur':dict(ns=85000000,selector_ms=8.5),'ten':dict(ns=100000000)}
        check(all(comparisons(metrics,scores)['gates'].values()),'positive gate control')
        return scores,metrics
    ss,mm = boundaries()
    def require_all():
        check(all(comparisons(mm,ss)['gates'].values()),'threshold veto')
    plant('short by one ID',require_all,ss['schur'],0,1)
    plant('selector over ten percent',require_all,mm['schur'],'selector_ms',8.500001)
    plant('one ns over time',require_all,mm['schur'],'ns',85000001)
    plant('ten round miss',require_all,ss,'ten',[2]*256)
    check(len(caught)>=20 and len(caught)==len(set(caught)),'fault suite')
    return caught


def main():
    check(Path.cwd()==HERE,'cwd')
    for p in sorted(HERE.rglob('*.py')):
        check(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(p.read_text()))),'bare assertion')
    hashes = {p:digest(p) for p in FILES}
    sealing = sys.argv[1:]==['--seal']
    if not sealing:
        expected = read(REPLAY)
        check(hashes==expected['hashes'],'evidence hashes')
    for line in Path('freeze.sha256').read_text().splitlines():
        key,filename = line.split('  ',1)
        if filename in FILES:
            check(key==hashes[filename],'freeze')
    rows,d,t,r,u = map(read,['inventory.json','results.json','telemetry.json','repair/results.json','repair/telemetry.json'])
    alg.stats_checks()
    out = build(rows,d,t,r,u)
    out.update(hashes=hashes,D4=alg.d4(),D7=alg.d7(),gram65=alg.rational65(),faults=faults(rows,d,t,r,u))
    if sealing:
        check(not Path(REPLAY).exists(),'already sealed')
        save(REPLAY,out)
    else:
        check(out==expected,'replay mismatch')
    print('D4',out['D4']['ratio'],'D7 TV',out['D7']['tv'],'Woodbury 65x65, 9 exact prefixes, GPU pivots OK')
    print('Paired sign tests, Holm family 6, 256 files')
    for k,v in out['main']['tests'].items():
        print(k,v['w'],v['l'],v['t'],'delta',v['delta'],'p',v['p'],'Holm',v.get('holm','descriptive'))
    print('Gates',json.dumps(out['gates'],sort_keys=True))
    print('Planted faults %d/%d, bare assertions 0'%(len(out['faults']),len(out['faults'])))
    print(out['verdict'])


if __name__=='__main__':
    main()

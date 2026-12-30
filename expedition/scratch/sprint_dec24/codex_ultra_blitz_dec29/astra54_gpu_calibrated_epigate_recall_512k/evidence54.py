"""Receipt validation, NVML integration and input parity in the standard library."""
from analysis54 import *
from lock54 import SOURCES,seals
from register54 import plan
import ast,operator
from bisect import bisect_left,bisect_right
SERVE=['serve_ladder','serve_first','serve_second','serve_dense']
TEST=['test_'+m+'0x'+str(s) for m in MODELS for s in SEEDS]
LABELS=['shadow_id','shadow_strict','fit_instruct','fit_base',*TEST,'live_cuts','live_0','live_1','live_2',*SERVE]
def expected_model(label):
    return 'base' if label.startswith(('test_base','fit_base')) else 'instruct'
def verify_freeze(label,run,freeze,models,after):
    m=expected_model(label)
    h=models[m]['fingerprint']
    check(freeze['worker']==label and freeze['model']==m and freeze['parameters']==1543714304 and freeze['trainable']==0,'model identity')
    check(run['opening_sha256']==h==run['closing_sha256']==freeze['before']==freeze['after'],'model fingerprint')
    check(run['guard']==run['offline']=='1' and run['device']=='NVIDIA GeForce RTX 3080 Laptop GPU','device')
    check(run['state']=='ok' and run['cleanup_ok'] is True and run['cleanup_bytes']==0,'worker cleanup')
    check(run['start']<=freeze['start']<freeze['end']<=run['end']<after[0] and 0<run['end']-run['start']<600*10**9,'worker chronology')
    check(len(after)==3 and after[1]==0 and 0<=after[2]<50,'post exit')
def integral(trace,span):
    check(len(span['intervals'])==1,'single synchronized measurement')
    a,b=span['intervals'][0]
    ts=[x[0] for x in trace]
    check(ts[0]<a[0]<b[0]<ts[-1],'measurement bounds')
    points=[a]+trace[bisect_right(ts,a[0]):bisect_left(ts,b[0])]+[b]
    sec=(b[0]-a[0])*1e-9
    area=sum((v[0]-u[0])*(v[1]+u[1]) for u,v in zip(points,points[1:]))
    j=area/2e12
    n=span['tokens']
    check(n in LENGTHS and len(points)>50 and sec>0 and j>0 and all(0<s[1]<200000 and s[2]>0 for s in points),'telemetry range')
    stats=dict(samples=len(points),seconds=sec,joules=j,nvml_avg_power_w=j/sec,energy_j_per_tok=j/n,energy_tok_per_j=n/j,energy_wh_run=j/3600)
    check(span==dict(stats,intervals=span['intervals'],tokens=n),'power integral')
    return stats,max(x[2] for x in points)
def verify_telemetry(power,run):
    trace=power['trace']
    check(power['units']==['monotonic_ns','mW','bytes'] and len(trace)>=100,'NVML sample count')
    check(all(0<t and 0<p<200000 and 0<mem<=8192*1048576 for t,p,mem in trace),'NVML units')
    check(all(b[0]>a[0] for a,b in zip(trace,trace[1:])) and max(x[2] for x in trace)==run['board_peak'],'NVML trace')
def worker_table(labels=LABELS):
    pr=obj('PREREGISTRATION.json');lock=obj('LOCK.json');op=obj('TEST_OPEN.json')
    previous=0;rows=[]
    for label in labels:
        tag='raw/'+label
        run,fr,power=[obj(tag+'.'+k+'.json') for k in ['run','freeze','power']]
        post=list(map(int,Path(tag+'.post_mib').read_text().split()))
        pre=int(Path(tag+'.pre_mib').read_text().split(',')[0])
        mem=int(Path(tag+'.mem_kib').read_text())
        check(pre<50 and mem>=10485760 and previous<run['start'],'guard admission')
        verify_freeze(label,run,fr,pr['models'],post)
        verify_telemetry(power,run)
        if label not in SERVE:check(not power['meters'],'unexpected serving')
        for f in ['guard.sh','worker54.py','engine52.py','fit52.py']:
            check(run['sources'][f]==pr['inputs'][f],'guard code')
        if label.startswith('shadow'):
            check(post[0]<pr['registered_ns'],'diagnostic phase')
        else:
            for f,h in pr['inputs'].items():
                if '/' not in f and f.endswith(('.py','.cu','.sh')) and f!='compile.sh':check(run['sources'][f]==h,'study source '+f)
            if label.startswith('fit'):
                check(pr['registered_ns']<run['start'] and post[0]<lock['locked_ns'],'fit chronology')
                for r,s in zip(fr['fits'],SEEDS,strict=True):
                    check(fr['start']<=r['start']<r['end']<=fr['end'] and r['seed']==s,'head fit')
                    check(r['sha']==lock['artifacts'][root(fr['model'],s)+'.pt'],'trained head')
            else:
                check(run['start']>op['opened_ns'],'opened test')
                for f,h in lock['sources'].items():
                    if f.endswith('.py'):check(run['sources'][f]==h,'locked eval source')
        log=Path(tag+'.log').read_text()
        check('"cleanup_ok": true' in log and 'closing_sha256 '+fr['after'] in log and label+' ok cleanup_bytes 0' in log,'log')
        previous=post[0]
        rows.append(dict(worker=label,device=run['device'],torch=run['torch'],model=fr['model'],before=fr['before'],after=fr['after'],
            start=run['start'],end=run['end'],elapsed=(run['end']-run['start'])/1e9,exit=post[1],post_ns=post[0],pre_MiB=pre,post_MiB=post[2],
            guard=run['guard'],available_KiB=mem,offline=run['offline'],peak_bytes=run['peak_bytes'],cleanup_bytes=run['cleanup_bytes'],cleanup_ok=run['cleanup_ok']))
    return rows
def serving():
    rows=[];gaps=[];idx=0
    lens,ev,lookup=read_bank('instruct',SEEDS[0]);by=partitions(lens)
    for label in SERVE:
        tag='raw/'+label;power=obj(tag+'.power.json');ms=power['meters'];z=obj(tag+'.serving.json')
        check(len(ms)==len(z)==(8 if label==SERVE[0] else 2),'paired measurements')
        for left,right in zip(z[::2],z[1::2],strict=True):
            n=LENGTHS[min(idx,4)]
            seq=sum([next(episodes(trial(SEEDS[0],131072,i),lens,by))[1] for i in range(4)],[]) if idx==6 else next(episodes(trial(SEEDS[0],n,3),lens,by))[1]
            pair=['LOCAL','WINNER-512K']
            check([left['mode'],right['mode']]==(pair[::-1] if idx%2 else pair),'counterbalancing')
            check(ms[left['key']]['intervals'][0][1][0]<ms[right['key']]['intervals'][0][0][0],'time order')
            check(left['token_sha']==right['token_sha'] and len(left['token_sha'])==64,'paired IDs')
            padded=0
            for j in range(0,len(seq),8192):
                sub=seq[j:j+8192]
                for lo,hi,b in [(0,16,160),(16,24,120),(24,32,96),(32,48,64),(48,80,40),(80,256,12)]:
                    padded+=math.ceil(sum(lo<lens[s]<=hi for s in sub)/b)*b*hi
            tab=Ledger()
            for s in seq:tab.step(*lookup[s])
            for r in [left,right]:
                check((r['n'],r['pin'])==encoded_identity(seq,lens) and r['n']==n and r['clauses']==len(seq) and r['padded']==padded,'serving stimulus')
                local=r['mode']=='LOCAL'
                check(r['proposed']==(0 if local else sum(bool(ev[s][2]) for s in seq)),'prompt count')
                check(r['result']==('' if local else sha(tab.packed())),'serving ledger')
                check(r['key']==r['mode']+'_'+str(n) and ms[r['key']]['tokens']==n,'NVML key')
                stats,board=integral(power['trace'],ms[r['key']])
                check(2900*1048576<r['allocated']<=r['reserved']<=8192*1048576 and 0<=r['prompt_ns']<stats['seconds']*1e9,'allocations')
                rows.append(dict(pair=idx+1,workload=label,mode=r['mode'],tokens=n,clauses=r['clauses'],padded=padded,proposals=r['proposed'],
                    prompt_seconds=r['prompt_ns']/1e9,**stats,tok_s=n/stats['seconds'],J_prompt=stats['joules'],allocated_MiB=r['allocated']/1048576,
                    reserved_MiB=r['reserved']/1048576,board_MiB=board/1048576,pin=r['pin'],token_sha=r['token_sha']))
            idx+=1
    for pair in range(1,9):
        sub=[r for r in rows if (r['pair']==pair if pair!=8 else r['pair'] in [5,6])]
        def total(k,mode):return sum(r[k] for r in sub if r['mode']==mode)
        def delta(k):return (total(k,'WINNER-512K')/total(k,'LOCAL')-1)*100
        gaps.append(dict(pair=pair if pair!=8 else 'pooled',tokens=sub[0]['tokens'],wall_pct=delta('seconds'),energy_pct=delta('joules'),
            tok_s=total('tokens','WINNER-512K')/total('seconds','WINNER-512K'),tok_J=total('tokens','WINNER-512K')/total('joules','WINNER-512K')))
    return dict(SERVING=rows,OVERHEAD=gaps)

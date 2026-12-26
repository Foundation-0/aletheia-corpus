"""CPU-only replay. Only the shuffled static samples determine the Step-0B verdict."""
import csv
from collections import defaultdict
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
from statistics import median
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from generate import design, shard, registry, kit, dial, need, SHARDS
from suite_common import FREE

def rows(name):
    with (ROOT/name).open(newline='') as fp:
        yield from csv.DictReader(fp)

def save(name,fields,records):
    with (ROOT/name).open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(fields.split())
        writer.writerows(records)

def load():
    for line in (ROOT/'acquisition.sha256').read_text().splitlines():
        digest,path=line.split()
        need(hashlib.sha256((ROOT/path).read_bytes()).hexdigest()==digest,'changed '+path)
    programs,keys=design()
    need((ROOT/'programs.csv').read_text()==programs and (ROOT/'registry.inc').read_text()==registry(keys),'schedule drift')
    for j in range(SHARDS):
        need((ROOT/f'generated/k{j}.cu').read_text()==shard(keys,j),'source drift')
    count=len(keys)
    log=(ROOT/'run.log').read_text()
    need('NVIDIA GeForce RTX 3080 Laptop GPU sm_86' in log and
         f'validated={262*count} kernels={count} warmups=100 rounds=31 seed=860222' in log,'acquisition protocol')
    instructions=list(rows('instructions.csv'))
    need(len(instructions)==count,'disassembly coverage')
    for row in rows('programs.csv'):
        uid=int(row['kernel'])
        hw=instructions[uid]
        n=int(row['n'])
        need(int(hw['kernel'])==uid and hw['waits']==row['waits'] and int(hw['commits'])==n and
             int(hw['LDGSTS128'])*512==n*int(row['read_bytes']) and
             int(hw['LDS128'])*512==n*int(row['sink_bytes']),'instruction mismatch')
    samples=defaultdict(list)
    seen=set()
    for row in rows('samples.csv'):
        mode=row['phase']
        rnd,pos,uid,t=(int(row[k]) for k in ('round','position','kernel','cycles'))
        need(mode in ('shuffle','repeat') and 0<=uid<count and 100<=t<2**40,'measurement')
        if mode=='shuffle':
            need(0<=pos<count and (rnd,pos) not in seen,'permutation')
            seen.add((rnd,pos))
        else:
            need(pos==rnd+100,'replay index')
        values=samples[mode,uid]
        need(rnd==len(values)<31,'round coverage')
        values.append(t)
    need(len(samples)==count*2 and all(len(s)==31 for s in samples.values()),'incomplete')
    print(f'sm_86 kernels={count} verified launches={262*count} min_cycles={min(map(min,samples.values()))}')
    return {k:median(v) for k,v in samples.items()}

def nearest(data,p):
    return sorted(data)[(p*len(data)+99)//100-1]

def pct(x):
    return f'{float(x*100):.9f}'

def judge(arm,times,checks,predictions,pairs):
    ps=kit.probes()
    ids={int(x['id']):int(x['kernel']) for x in rows('programs.csv') if x['arm']==arm}
    t={i:times['shuffle',u] for i,u in ids.items()}
    save('measured_'+arm+'.csv','id time',sorted(t.items()))
    result=kit.judge(t)
    th,tau,c=(result[k] for k in ('theta','tau','overhead'))
    a,b,pr,pw,shared=th
    topo='shared' if shared<FREE else 'separate'
    ports=min(pr,shared)
    groups=defaultdict(list)
    pred,err={},{}
    for p in ps:
        i=p['id']
        m=dial.Machine(p['tiles'],p['buffers'],*th)
        ticks,r,w=dial.run_in_order(m,kit.probe_order(p))
        need(ticks==kit.predict(th,p) and not dial.violations(m,r,w),'invalid schedule')
        checks.append(' '.join(map(str,[m.n,m.buffers,*th,ticks,*r,*w])))
        pred[i]=tau*ticks+c
        e=(pred[i]-t[i])/t[i]
        if p['split']=='holdout':
            groups[m.n,m.buffers].append(i)
            err[i]=abs(e)
        predictions.append([arm,*p.values(),ids[i],t[i],times['repeat',ids[i]],ticks,
                            f'{float(pred[i]):.9f}',pct(e),pct(abs(e))])
    strict=flips=0
    for (n,B),group in groups.items():
        for i in group:
            for j in group:
                if pred[i]<pred[j]:
                    strict+=1
                    flip=100*t[i]>103*t[j]
                    flips+=flip
                    pairs.append([arm,n,B,i,j,t[i],t[j],pct(F(t[i],t[j])-1),int(flip)])
    stats=[median(err.values()),nearest(err.values(),90),nearest(err.values(),95),max(err.values())]
    need(len(err)==result['holdout']==186 and stats[0]==result['median_error'],'median')
    need((strict,flips)==(result['pairs'],result['flips']),'ranking')
    need(result['pass']==(stats[0]<=F(1,20) and flips==0),'gate')
    print(arm,kit.describe(result))
    print(f'{arm} {topo} P={ports} a={a} b={b} L_hold={a+b} tick={float(tau):.12f} overhead={float(c):.12f}')
    print('blind median/p90/p95/max (%)','/'.join(map(pct,stats)),f'reversals={flips}/{strict} worst_id={max(err,key=err.get)}')
    return dict(judge_pass=result['pass'],ports=topo,P=ports,a=a,b=b,L_hold=a+b,tick=str(tau),overhead=str(c),
                median_p90_p95_max_pct=[str(100*x) for x in stats],reversals=flips,pairs=strict)

def ratio(x):
    return f'{float(x):.9f}'

def controls(times):
    sweep=defaultdict(dict)
    depth=[]
    for row in rows('programs.csv'):
        uid,n,b=(int(row[k]) for k in ('kernel','n','b'))
        tag=row['order']
        t=times['shuffle',uid]
        if row['arm']=='sweep':
            sweep[n,b][tag]=t
        if row['arm']=='depth':
            depth.append([b,tag,'fence' if row['param']=='1' else 'static',row['read_bytes'],row['sink_bytes'],
                          uid,row['prewaits'],t,times['repeat',uid]])
    save('depth.csv','b order arm read_bytes sink_bytes kernel prewaits cycles repeat_cycles',depth)
    out=[]
    values=defaultdict(list)
    for (n,b),modes in sorted(sweep.items()):
        l,f,s=(modes[k] for k in ('linear','batched','naive'))
        speeds=F(s,l),F(f,l),F(s,f)
        out.append([n,b,l,f,s,*map(ratio,speeds)])
        values[b].append(speeds)
        values['all'].append(speeds)
        if n==64: print(f'N64 B{b} linear/batched/naive cycles={l}/{f}/{s}')
    need(len(out)==294 and len(depth)==192,'controls')
    save('speedups.csv','n b linear batched naive naive_over_linear batched_over_linear naive_over_batched',out)
    for k,v in values.items():
        med=[median(x) for x in zip(*v)]
        print(f'B={k} cells={len(v)} median naive/linear batched/linear naive/batched',
              *map(ratio,med),f'linear beats batch={sum(x[1]>1 for x in v)}')

def main():
    times=load()
    checks,pred,pairs=[],[],[]
    summary={arm:judge(arm,times,checks,pred,pairs) for arm in ('static','fence')}
    verified=subprocess.run([ROOT/'verify_predictions'],input='\n'.join(checks)+'\n',capture_output=True,text=True,check=True)
    need(int(verified.stdout)==len(checks)==444,'verifier')
    print('dial_verifier.hpp verified=444')
    save('predictions.csv','arm id split n b order param kernel cycles repeat_cycles ticks predicted signed_pct abs_pct',pred)
    fields='arm n b faster_id slower_id faster_cycles slower_cycles excess_pct reversal'
    save('pairs.csv',fields,pairs)
    save('reversals.csv',fields,[x for x in pairs if x[-1]])
    controls(times)
    primary=summary['static']
    ok=primary['judge_pass'] and primary['pairs']>150
    summary['STEP0B_CP_ASYNC_STATIC']='PASS' if ok else 'FAIL'
    (ROOT/'exact_scores.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
    print('STEP0B_CP_ASYNC_STATIC='+summary['STEP0B_CP_ASYNC_STATIC'])
    return int(not ok)

if __name__=='__main__':
    sys.exit(main())

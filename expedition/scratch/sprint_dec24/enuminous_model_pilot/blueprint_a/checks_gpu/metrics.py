import csv, datetime, hashlib, sys, math, statistics, dataclasses, json
from decimal import Decimal
from pathlib import Path
d=Path(__file__).resolve().parent
sys.path.insert(0,str(d.parent))
import zoo_replay_a as zoo
import numpy as np

def check(cond, msg):
    if not cond: raise ValueError(msg)

def read(file):
    return json.loads((d/file).read_bytes())

def write(file,value):
    (d/file).write_text(json.dumps(value,indent=2,allow_nan=False,sort_keys=True)+'\n')

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

cfg=read('../stage1_a.json')
m=read('measured.json')
dec=read('decision.json')
f=read('freeze.json')
cold=read('cold_reload.json')
check((d/'guard.stdout').read_bytes()==(d/'decision.json').read_bytes() and read('guard.exit')==0,'guard')
check(all(dec[k]==v for k,v in m.items()) and set(dec)-set(m)=={'freeze_sha256','seconds','peak_reserved_gib','preregistration'},'measured decision')
check(sha(d/'freeze.json')==dec['freeze_sha256'],'freeze')
gate,evaluate=zoo.external_modules()
verdict,evidence,premises=zoo.evaluate_studies(m['studies'],gate,evaluate)
lineage=gate.assess(evidence,premises,scope='study')
check(all(m[k]==v for k,v in json.loads(json.dumps(verdict)).items()),'lineage and Zoo')
z=dict(CAT_inputs={s:t['CAT'] for s,t in m['studies'].items()},CAT=m['CAT'],TURTLE=m['TURTLE'],zoo_verdict=m['zoo_verdict'],vetoes=m['vetoes'],lineage=dataclasses.asdict(lineage),numeric_pass=m['numeric_pass'],outcome=m['outcome'])
write('zoo_lineage.json',z)
before=d/'weights.before.tsv'
after=d/'weights.after.tsv'
check(before.read_bytes()==after.read_bytes(),'inventory drift')
inventory=dict(files_and_symlinks=len(before.read_bytes().splitlines()),sha256=sha(before),byte_identical=True,new_files=0)
write('weights.json',inventory)
samples=[]
with (d/'nvml.csv').open() as fp:
    for t,p,mem,util in csv.reader(fp,skipinitialspace=True):
        samples.append((datetime.datetime.strptime(t,'%Y/%m/%d %H:%M:%S.%f'),Decimal(p),int(mem),int(util)))
power=[x[1] for x in samples]
intervals=[Decimal(str((b[0]-a[0]).total_seconds())) for a,b in zip(samples,samples[1:])]
check(min(intervals)>0 and max(intervals)<2 and not (d/'nvml.err').stat().st_size,'nvml')
duration=sum(intervals)
joules=sum(dt*(a+b)/2 for dt,a,b in zip(intervals,power,power[1:]))
telemetry=dict(samples=len(samples),duration_s=float(duration),sample_mean_W=float(sum(power)/len(power)),time_mean_W=float(joules/duration),peak_W=float(max(power)),joules=float(joules),Wh=float(joules/3600),peak_used_MiB=max(x[2] for x in samples),peak_util_pct=max(x[3] for x in samples),guard_wall_s=float((d/'time.log').read_text().split()[0].split('=')[1]),stage_s=dec['seconds'],peak_reserved_GiB=dec['peak_reserved_gib'])
write('telemetry.json',telemetry)
t,u,g='rsi_coord','uniform_search','grad_only'
studies={}
for s,spec in cfg['studies'].items():
    r=read(s+'.json')
    replay=read('replay_'+s+'.json')
    check(replay==dict(r,cold_reload_max_abs_diff=0.0) and sha(d/(s+'.json'))==m['receipts_sha256'][s],'study receipt')
    check(r['contrasts']==m['studies'][s],s)
    rows={a:np.array(v) for a,v in r['rows'].items()}
    N=96*128
    rng=np.random.Generator(np.random.PCG64(spec['seed']))
    samples=rng.integers(96,size=(2000,96))
    stats={}
    for a in (t,u,g):
        c,w=map(int,rows[a].sum(0))
        state=dict(correct_count=c,wrong_count=w,points=c-2*w,correct=c/N,conditional_accuracy=c/(c+w),false=w/N,coverage=(c+w)/N,utility=(c-2*w)/N)
        check(all(state[k]==v for k,v in r['contrasts']['metrics'][a].items()),a+' rates')
        for ref in (u,g):
            delta=rows[a]-rows[ref]
            dc,dw=map(int,delta.sum(0))
            scores=delta[:,0]-2*delta[:,1]
            lo=int(np.partition(scores[samples].sum(1),49)[49])
            contrast=dict(gain=(dc-2*dw)/N,lower=lo/N,delta_false=dw/N,delta_coverage=(dc+dw)/N)
            if a==t and ref==u:
                check(all(r['contrasts'][k]==v for k,v in contrast.items()),'contrast')
            state[ref]=dict(contrast,correct_change=dc,wrong_change=dw,points_change=dc-2*dw,lower_points=lo)
        stats[a]=state
    studies[s]=stats
gains=[v[t][u]['gain'] for v in studies.values()]
effects=[math.tanh(x/.02) for x in gains]
score=statistics.mean(effects)*(1-min(1,statistics.pstdev(effects)))
check(statistics.mean(gains)==m['macro'] and score==m['TURTLE']['invariant_score'],'macro/TURTLE')
gates=dict(macro=m['macro']>=.01,score=score>=.18,positives=m['zoo_verdict']['positive_groups']>=3,vetoes=m['vetoes']==0 and not m['zoo_verdict']['veto'],supported=m['zoo_verdict']['label']=='supported',accepted=lineage.status=='accepted' and lineage.qualifying_lineages>=3 and lineage.effective_lineages>=3,peak=0<dec['peak_reserved_gib']<=6.5,elapsed=0<dec['seconds']<2100,overlap=m['intersection_64grams']==0,finite=cold['finite'],cold=cold['max_abs_logit_diff']==m['cold_reload_max_abs_diff']==max(f['calibration_cold_reload_max_abs_diff'].values())==0.0,budgets=f['optimizer_steps']==128 and all(x['evaluations']==65 for x in f['calibration'].values()))
for s,st in studies.items():
    c=st[t][u]
    gates.update({s+'_gain':c['gain']>0,s+'_bound':c['lower']>0,s+'_false':c['delta_false']<=.002,s+'_coverage':c['delta_coverage']>=-.01})
check(all(gates.values())==(dec['outcome']=='REVIEW_FOR_PROMOTION'),'outcome drift')
write('metrics.json',dict(verdict='PROMOTE_TO_STAGE2' if all(gates.values()) else 'KILLED_STAGE1',checks=gates,studies=studies,macro=m['macro'],telemetry=telemetry,zoo=z,inventory=inventory,cold_max_abs_logit_diff=cold['max_abs_logit_diff'],gains=f['gains'],calibration=f['calibration']))
print(telemetry,inventory,gates,sep='\n')
for s,v in studies.items():
    for a,x in v.items(): print(s,a,x['correct_count'],x['wrong_count'],x['points'],x[u]['points_change'],x[g]['points_change'])

"""Recompute paired statistics from frozen rows, then integrate observed board power."""
from pathlib import Path
from datetime import datetime
import csv, sys, json, math, statistics, re, hashlib
from dataclasses import asdict
import numpy as np
C=Path(__file__).resolve().parent
sys.path.insert(0,str(C.parent))
import pilot_c_stage1_v1_1 as p
import zoo_replay_c_v1_1 as zoo
def get(path):
    return json.loads(path.read_bytes())
def telemetry(prefix=''):
    samples=[]
    for ts,w,m,u in csv.reader((C/(prefix+'nvml.csv')).read_text().splitlines()):
        samples.append((datetime.strptime(ts,'%Y/%m/%d %H:%M:%S.%f'),float(w),int(m),int(u)))
    gaps=[(b[0]-a[0]).total_seconds() for a,b in zip(samples,samples[1:])]
    p.require(len(samples)>1 and min(gaps)>0 and not (C/(prefix+'nvml.err')).stat().st_size,'NVML sampling')
    joules=math.fsum(t*(a[1]+b[1])/2 for t,a,b in zip(gaps,samples,samples[1:]))
    elapsed=math.fsum(gaps)
    m,s=re.search(r'real\s+(\d+)m([\d.]+)s',(C/(prefix+'wall.log')).read_text()).groups()
    return dict(wall_seconds=int(m)*60+float(s),nvml_samples=len(samples),
                nvml_seconds=elapsed,nvml_max_gap_seconds=max(gaps),
                nvml_avg_power_w=joules/elapsed,nvml_peak_power_w=max(r[1] for r in samples),
                nvml_energy_j=joules,energy_wh_run=joules/3600,
                nvml_peak_mem_mib=max(r[2] for r in samples),nvml_peak_util_pct=max(r[3] for r in samples))

def combined():
    first=telemetry()
    if not (C/'recovery_exit.txt').exists():
        return first
    second=telemetry('recovery_')
    total={k:first[k]+second[k] for k in ('nvml_samples','nvml_seconds','nvml_energy_j','wall_seconds')}
    total.update({k:max(first[k],second[k]) for k in ('nvml_max_gap_seconds','nvml_peak_power_w','nvml_peak_mem_mib','nvml_peak_util_pct')})
    total.update(energy_wh_run=total['nvml_energy_j']/3600,nvml_avg_power_w=total['nvml_energy_j']/total['nvml_seconds'],
                 primary=first,supplemental=second)
    return total

def checks():
    supplement=(p.ROOT/'supplement.json').is_file()
    source=p.ROOT/('supplement.json' if supplement else 'decision.json')
    d=get(source)
    stdout=(C/('recovery_stage.stdout' if supplement else 'stage.stdout')).read_bytes().splitlines()[-1]
    measured=get(C/'measured.json')
    p.require(d==json.loads(stdout) and all(d[k]==v for k,v in measured.items() if k!='mode'),
              'measured replay mismatch')
    f=p.checked_json(p.ROOT/'freeze.json',d['freeze_sha256'])
    t=p.checked_json(p.ROOT/'search.json',f['search_sha256'])
    a=p.checked_json(p.ROOT/'angles.json',f['angles_sha256'])
    fixed='fixed_hadamard_sign'
    teacher='bf16_teacher'
    baseline='unrotated_lut4'
    cal={teacher:dict(kl=0.0,nll=t['teacher_calibration_nll']),
         baseline:dict(kl=t['unrotated_calibration_kl'],ties=t['final_midpoint_ties'][baseline]),
         fixed:dict(kl=t['traces']['rot_rsi'][0]['kl'],angles=f['fixed_angles'],ties=f['fixed_ties'])}
    for arm,tr in t['traces'].items():
        accepted=[i for i,q in enumerate(tr[1:],1) if q['accepted']]
        last=tr[accepted[-1] if accepted else 0]
        p.require(last['angles']==a[arm] and last['kl']==min(q['kl'] for q in tr),'champion')
        cal[arm]=dict(kl=last['kl'],angles=a[arm],accepted=accepted,proposals=len(tr)-1,
                      distinct=len({tuple(q['angles']) for q in tr}),ties=t['final_midpoint_ties'][arm])
    gate,_=zoo.external()
    out,ev,locks={},{},{}
    for name,spec in p.CFG['studies'].items():
        study=p.checked_json(p.ROOT/(name+'.json'),d['receipts'][name])
        rows=study['rows']
        table={arm:np.array([[r['arms'][arm][k] for r in rows] for k in ('kl','nll')]) for arm in p.ARMS}
        table[fixed]=np.array([[r[k] for r in study[fixed]] for k in ('kl','nll')])
        table[teacher]=np.array([[0.0]*len(rows),study['teacher_nll']])
        p.require(all(a.shape==(2,96) and np.isfinite(a).all() for a in table.values()),'row integrity')
        means={k:dict(kl=float(v[0].mean()),nll=float(v[1].mean())) for k,v in table.items()}
        draws=np.random.Generator(np.random.PCG64(spec['seed'])).integers(96,size=(2000,96))
        contrasts={}
        for arm in (*p.CONTROLS,fixed):
            delta,nll=table[arm]-table['rot_rsi']
            lower=float(np.partition(delta[draws].mean(axis=1),49)[49])
            pair=dict(gain=float(delta.mean()),nll_gain=float(nll.mean()),lower=lower)
            if arm!=fixed:
                p.require(all(d['pairs'][name][arm][k]==v for k,v in pair.items()),'contrast mismatch')
            contrasts[arm]=dict(**pair,wins=int((delta>0).sum()),ties=int((delta==0).sum()))
        g=min(contrasts[k]['gain'] for k in p.CONTROLS)
        p.require(g==d['gains'][name],'g_j')
        out[name]=dict(n=len(rows),tokens=sum(r['tokens'] for r in rows),g=g,means=means,
                       deltas=contrasts,s16=study['s16_all_rows'],peak=study['peak_reserved_gib'])
        src=gate.Source(spec['root'],spec['artifact'],spec['seed'],p.CFG['base']['metadata_sha256']['tokenizer.json'],
                        p.study_plan(name)['cut'],spec['study'])
        locks[spec['lock']]='verified'
        ev[name]=gate.Evidence(name,src,str(g),True,((spec['lock'],),))
    status=gate.assess(ev.values(),locks,scope='study',min_lineages=3)
    p.require(status.status==d['study_gate'] and status.effective_lineages==d['lineages'],'lineage mismatch')
    macro=statistics.mean(x['g'] for x in out.values())
    pairs=[v['deltas'][arm] for v in out.values() for arm in p.CONTROLS]
    passed=macro>=.0002 and all(x['gain']>0 and x['lower']>0 and x['nll_gain']>=0 for x in pairs)
    p.require(macro==d['macro_gain'] and passed==d['statistical_pass'],'statistical mismatch')
    z=d['TURTLE']
    promote=(passed and d['turtle_input']['invariant_score']>=.18 and z['positive_groups']>=3 and
             not z['veto'] and z['label']=='supported' and status.status=='accepted' and all(d['checks'].values()))
    p.require(promote==(d['outcome']=='REVIEW_FOR_PROMOTION'),'decision mismatch')
    cold=get(C/'cold_reload.json')
    p.require(cold['max_abs_diff']==0 and cold['freeze_sha256']==d['freeze_sha256'],'CPU cold check')
    p.require((C/'after.nul').read_bytes()==(C/'before.nul').read_bytes(),'inventory drift')
    p.require(get(C/'torch_teardown.json')['allocated']==0 and not (C/'final_apps.csv').stat().st_size and
              not (C/'stage_processes.txt').stat().st_size,'teardown')
    return dict(calibration=cal,studies=out,macro_gain=macro,lineage=asdict(status),checks=d['checks'],
                TURTLE=z,CAT=d['CAT'],stage_seconds=d['seconds'],peak_reserved_gib=d['peak_reserved_gib'],
                decision_sha256=p.sha(p.ROOT/'decision.json'),assessment_sha256=p.sha(source),**combined(),
                verdict='PROMOTE_TO_STAGE2' if promote and not supplement else 'KILLED_STAGE1')
print(json.dumps(checks(),indent=2,allow_nan=False))

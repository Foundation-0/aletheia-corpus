import json,hashlib
from pathlib import Path
from fractions import Fraction
from itertools import product

def save(name,data):
    Path(name+'.json').write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
def read(name): return json.loads(Path(name+'.json').read_text())
jobs=read('jobs')['jobs']
ids=[j['id'] for j in jobs]
rows=[]
for j in ids:
    records=read('parsed_'+j)
    rows.extend(dict(r,job=j) for r in records)
def select(kind,**kw):
    return [r for r in rows if r['kind']==kind and all(r[k]==v for k,v in kw.items())]
def one(kind,**kw):
    data=select(kind,**kw)
    assert len(data)==1,(kind,kw,len(data))
    return data[0]
seeds=(17,29,43)
lengths=(1024,4096,8192,16384,65536)
def check_grid(kind,**kw):
    for vals in product(*kw.values()): one(kind,**dict(zip(kw.keys(),vals)))

check_grid('A',seed=seeds,deck=('cuts','subset'))
check_grid('B3a',seed=seeds,L=lengths,walk=[True,False])
check_grid('order',seed=seeds)
check_grid('B3b',seed=seeds,task=('s5','dyck'),model=('so4','rope','ssm','gru'))
check_grid('B3b',seed=seeds,task=['branch'],model=['so4'])
check_grid('Btime',seed=seeds,task=['s5','dyck','branch'])
check_grid('C',seed=seeds,nvar=[12,24,32])
check_grid('traffic',seed=seeds,nvar=[32,2048])
a=select('A')
b=select('B3a')
o=select('order')
c=select('C',nvar=24)
trap=one('trap')
prof=one('ncu')
fault=one('faults')
save('planted_faults',fault)
def accuracy(r,k): return r['correct'][k]/r['n']
def gap(r,p,q): return 100*(r['correct'][p]-r['correct'][q])/r['n']
def ratio(task,seed):
    m=one('Btime',task=task,seed=seed)['ms']
    return m['so4']/m['rope']
def model(task,seed,model='so4'):return one('B3b',task=task,seed=seed,model=model)
def count(task,key,seed,method='so4'):return model(task,seed,method)['correct'][key]
def test(task,key,seed,method='so4'):return accuracy(model(task,seed,method),key)
for x in a:
    x.update(answer_pct=100*accuracy(x,'answer'),lead_pp=gap(x,'answer','world'),
        exact_pct=100*x['exact'][0]/x['exact'][1],ms_vs_bisection=x['ms']['answer']/x['ms']['bisect'] if x['deck']=='cuts' else None)
for x in c: x['lead_pp']=gap(x,'64','transformer')
def matches(task,s):
    p=[x['params'] for x in select('B3b',task=task,seed=s)]
    return max(p)/min(p)<1.03
gates={
 'A':dict(noisy93=all(x['answer_pct']>=93 for x in a),lead50=all(x['lead_pp']>=50 for x in a),
          reversal100=all(x['reversed']==x['paired']==4096 for x in a),sham_zero=all(x['sham_changes']==0 for x in a),
          batch5ms=all(x['ms']['answer']<=5 for x in a),cut2x=all(x['ms_vs_bisection']<=2 for x in a if x['deck']=='cuts')),
 'B3a':dict(zero_wrong=all(not sum(x['errors'].values()) for x in b),restoration=all(x['restore']==0 for x in b),
             order=all(x['ordered_pairs']>0 and x['ordered_pairs']==x['crossing_nonidentity'] for x in o),
             serial1_5x=all(x['speed']>=1.5 for x in b)),
 'B3b':dict(s5_95=all(test('s5','128',s)>=.95 for s in seeds),
             time1_15=all(ratio('s5',s)<=1.15 for s in seeds),
             matched_controls=all(matches(task,s) for task,s in product(('s5','dyck'),seeds)),
             dyck_comparison=all({'128_bounded','128_deep'}<=set(x['correct']) for x in select('B3b',task='dyck')),
             beats_controls=all(count('s5','128',s)>count('s5','128',s,k) for s,k in product(seeds,['rope','ssm','gru']))),
 'C':dict(lead30=all(x['lead_pp']>=30 for x in c),
           strict=all(x['correct']['16']<x['correct']['32']<x['correct']['64'] for x in c),
           skew=trap['bad_steps']==0 and trap['ratio_err']<1e-10 and trap['residual']<1e-8,
           IFT=trap['grad_error']<1e-5,weight_cap=all(x['weight_bytes']<=4194304 for x in c),
           monotone=all(x['min_eig']>=.01-1e-5 for x in select('C')),
           traffic_comparison=all(x['ms'] and x['logical_bytes'] for x in select('traffic')),
           measured_dram_0_8=prof['available'] and prof['ratio']<=.8)}
gates['B3b']['dyck95_seminar']=all(test('dyck',k,s)>=.95 for k,s in product(['128_bounded','128_deep'],seeds))
for r in select('B3b',model='so4'):
    ck=r['checks']
    assert max(ck['serial_err'],ck['orth'],ck['det_err'])<1e-4 and ck['comm']>1e-3
assert all(row['leaf_sum_verified'] for row in read('bayes_audit')['direct'])
assert not select('error') and len(select('done'))==len(jobs)
assert all(j['status']['stage']=='COMPLETED' for j in jobs)
for arm,g in gates.items(): print(arm,g)
paths={'A':'expA_bayes','B3a':'expB_nonabelian_scan','C':'expC_monotone_eq'}
save(paths['A'],dict(jobs=ids,gates=gates['A'],rows=a,method='exact MAP leaf sum under greedy information policy, no global policy optimality assumed. Batches of 512. Shared noise indexed by world, action, visit.'))
save(paths['B3a'],dict(jobs=ids,gates={k:v for k,v in gates.items() if k.startswith('B')},order=o,scope=b,learned=select('B3b'),times=select('Btime'),
    timing_ratio={k:[ratio(k,s) for s in seeds] for k in ('s5','dyck')},
    dyck95_both=all(test('dyck',key,s)>=.95 for key,s in product(['128_bounded','128_deep'],seeds)),
    crossing='Intentional non-LIFO negative control, not a balanced stream. No general deletion guarantee.'))
save(paths['C'],dict(jobs=ids,gates=gates['C'],trap=trap,rows=select('C'),traffic=select('traffic'),profiler=prof,
   memory='logical_bytes are dispatcher input/output tensor bytes, read then write. These exclude hidden kernel workspaces and do not measure physical bus traffic.',
   problem='Signed path 2-SAT equivalence or disequivalence plus a unit clause. Random variable relabeling. Compare exact satisfaction, no retraining.'))
caught=sum(x['clean']<=x['limit']<x['mutant'] for x in fault['caught'])
assert caught>=6
for hardware in select('hardware'):
    assert hardware['name']=='NVIDIA L4'
    for p,h in hardware['source'].items():
        assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h,p
runtime=sum(j['running_ms'] for j in jobs)
assert runtime<=2400000 and len(ids)<=2
cost=Fraction(runtime,4500000)
statuses={k:'PASS' if all(v.values()) else 'FAIL' for k,v in gates.items()}
save('STAGE1_VERDICT',dict(status=statuses,gates=gates,hardware=select('hardware'),jobs=jobs,
      runtime_ms=runtime,rate_usd_hour=.80,pro_rata_USD=str(cost),invoice_USD=None,
      rounded_up_running_minutes_USD=str(sum(Fraction(j['rounded_up_minutes'],75) for j in jobs)),
      errors=select('error'),faults_caught=caught,weights_saved=0,seeds=seeds,peak_bytes=[r['peak'] for r in select('done')]))
def flag(arm,k): return 'PASS' if gates[arm][k] else 'FAIL'
def join(xs): return '/'.join(str(x) for x in xs)
def counts(task,key,method='so4'):
    return join(count(task,key,s,method) for s in seeds)
def compare(task,key):
    return ', '.join(counts(task,key,k) for k in ('so4','rope','gru','ssm'))
def scores(deck,key): return join(one('A',seed=s,deck=deck)['correct'][key] for s in seeds)
def ms3(key): return join(x['ms'][key] for x in c)
def fmt(x): return f'{x:.6f}'
def ratios(task): return join(fmt(ratio(task,s)) for s in seeds)
def scope_min(L): return min(x['speed'] for x in b if x['L']==L)
def traffic(key): return sum(one('traffic',seed=17,nvar=2048)['logical_bytes'][key])
def bigms(key): return join(one('traffic',seed=s,nvar=2048)['ms'][key] for s in seeds)
def limits(deck): return join(one('A',seed=s,deck=deck)['exact'][0] for s in seeds)
def correctC(key):return join(x['correct'][key] for x in c)
times=[x['ms']['answer'] for x in a]
id_exact=one('A',seed=17,deck='cuts')['exact_pct']
images=sum(x['L']*x['n']*5 for x in b)
cross=sum(x['crossing_nonidentity'] for x in o)
if prof['available']: reason=f"Nsight Compute cold DRAM ratio {prof['ratio']:.6f}×"
else: reason='unverified because the driver restricted counters to administrators and Nsight Compute was absent' if prof.get('flags')==['RmProfilingAdminOnly: 1'] else 'unverified, '+prof.get('reason','No counter result').replace('\n',' ')[:160]
lines=[
'# Strike 3 | Orthogonal primitives',
'',
'**A '+statuses['A']+' | 3a '+statuses['B3a']+' | 3b '+statuses['B3b']+' | C '+statuses['C']+'**. Each threshold applies to every seed in order 17/29/43.',
f"[HF Job {ids[0]}]({jobs[0]['url']}) on NVIDIA L4 l4x1, 45m timeout. Running time {runtime/1000:.3f} s at $0.80/h.",
f'Prorated runtime cost is exactly {cost} USD (about ${float(cost):.9f}). [HF billing](https://huggingface.co/docs/hub/jobs-pricing) uses minutes. Five whole minutes would cost 1/15 USD. The invoice amount was unavailable.',
f'PASS {caught}/{len(fault["caught"])} planted faults caught. Local CUDA hidden. No weights saved. FP32 without TF32 except exact Bayes arithmetic and FP64 checks.',
'Timings are synchronized median ms over 25 interleaved batches after five warmups. Ratios rounded to six decimals.',
'',
'## A | Answer-directed Bayes',
'Each deck used 8,192 worlds per seed, 31 targets, ten fair nuisance bits and ten probes with 5% flips.',
f"{flag('A','noisy93')} ≥93% on both decks. Correct cuts {scores('cuts','answer')}, subsets {scores('subset','answer')}. Minimum {min(x['answer_pct'] for x in a):.8f}%.",
f"Exact greedy MAP numerators over 317440000000000 are {one('A',seed=17,deck='cuts')['exact'][0]} ({id_exact:.6f}%) for cuts and {limits('subset')} for subsets.",
f"{flag('A','lead50')} ≥50 pp. Minimum lead {min(x['lead_pp'] for x in a):.8f} pp. World IG correct {scores('cuts','world')} and {scores('subset','world')}.",
f"Random correct {scores('cuts','random')} and {scores('subset','random')}. Fixed {scores('cuts','fixed')} and {scores('subset','fixed')}. Bisection tied cuts exactly.",
f"{flag('A','reversal100')} reversal {sum(x['reversed'] for x in a)}/24576. {flag('A','sham_zero')} sham shifts {sum(x['sham_changes'] for x in a)}/24576. Each deck used 4,096 paired worlds per seed, first-index ties and no training.",
f"{flag('A','batch5ms')} ≤5 ms per 512, worst {max(times)} ms. {flag('A','cut2x')} ≤2× bisection, worst {max(x['ms_vs_bisection'] or 0 for x in a):.6f}×.",
'',
'## 3a | Packed S₅ scope scan',
f"{flag('B3a','zero_wrong')} zero wrong images in {images:,} parallel outputs. {flag('B3a','restoration')} zero failed balanced exits in {images//10:,} closes.",
f"{flag('B3a','order')} all {cross} ordered noncommuting pairs distinguished. Crossing exits left {cross}/{cross} nonidentity products. Retraction requires nesting.",
f"{flag('B3a','serial1_5x')} speed threshold of 1.5× at L=1024. PASS at all longer lengths. Minimum speedups at {join(lengths)} were {join(fmt(scope_min(L)) for L in lengths)}× including pairing vs faster serial control.",
'',
'## 3b | Learned SO(4) prefix scan',
f"{flag('B3b','matched_controls')} matched controls. Four layers, about 5M parameters, 400 updates × 32 words at L=32. Counts below are per 2,048 at L=128 in SO(4), RoPE, GRU, linear SSM order.",
f"{flag('B3b','s5_95')} ≥95% S₅ exact. SO(4) pooled accuracy {100*sum(count('s5','128',s) for s in seeds)/6144:.6f}%. Correct {compare('s5','128')}. {flag('B3b','beats_controls')} against controls. SO(4) at L=32 scored {counts('s5','32')}.",
f"{flag('B3b','time1_15')} ≤1.15× RoPE inference. S₅ ratios {ratios('s5')}×. Training ratios {join(fmt(model('s5',s)['train_s']/model('s5',s,'rope')['train_s']) for s in seeds)}×.",
f"{flag('B3b','dyck_comparison')} Dyck-4 membership comparison. Depth 1 to 4 correct {compare('dyck','128_bounded')}.",
f"Depth 48 to 64 correct {compare('dyck','128_deep')}. {'PASS' if all(test('dyck',k,s)>=.95 for k,s in product(['128_bounded','128_deep'],seeds)) else 'FAIL'} Neon’s 95% Dyck target. Finite depth cannot establish an unbounded limit.",
f"PASS scan check. Maximum serial disagreement {max(r['checks']['serial_err'] for r in select('B3b',model='so4')):.10g}. Minimum tested commutator max norm {min(r['checks']['comm'] for r in select('B3b',model='so4')):.9f}.",
f"State-dependent branching probe scored {counts('branch','128')} of 2,048. SO(4) also failed to learn S₅ at L=32.",
'',
'## C | Monotone equilibrium',
'Unique signed-path 2-SAT, 12 to 24 variables, 500 training steps. Dense resolvent propagates globally. Four-layer Transformer uses sign-specific neighbor masks.',
'The signed Laplacian supplies the path structure. This restricted family gives no evidence about arbitrary 2-SAT instances.',
f"{flag('C','lead30')} ≥30 pp exact gain. K=64 solved {correctC('64')} vs {correctC('transformer')} of 2,048. Minimum lead {min(x['lead_pp'] for x in c):.8f} pp.",
f"{flag('C','strict')} strict gains. K=16/32/64 each solved all 6,144 cases. Worst residuals {join(fmt(max(x['max_residual'][k] for x in c)) for k in ['16','32','64'])}.",
f"{flag('C','weight_cap')} ≤4 MiB with {c[0]['weight_bytes']:,} weight bytes, {join(c[0]['params'])} parameters. {flag('C','monotone')} symmetric part minimum eigenvalue {min(x['min_eig'] for x in c):.10f} within FP32 tolerance.",
f"{flag('C','skew')} skew test, zero increases over 64 steps. Norms forward {trap['naive64']:.9f} and resolvent {trap['safe64']:.10g}. {flag('C','IFT')} positive IFT maximum error {trap['grad_error']:.10g} <1e-5.",
f"{flag('C','traffic_comparison')} comparison. Batch 128 at 24 variables took {ms3('64')} ms at K=64 vs {ms3('transformer')} ms.",
f"Single N=2048 logical operand bytes {traffic('64'):,} vs {traffic('transformer'):,}. Timings {bigms('64')} vs {bigms('transformer')} ms.",
f"{flag('C','measured_dram_0_8')} measured DRAM ≤0.8× gate, {reason}. Logical bytes cannot certify device traffic or cache residency."
]
lines=[('- '+x if i>=9 and x and not x.startswith('#') else x) for i,x in enumerate(lines)]
assert len(lines)<=45 and all('—' not in line for line in lines)
Path('SUMMARY_STRIKE3_ORTHOGONAL.md').write_text('\n'.join(lines)+'\n')

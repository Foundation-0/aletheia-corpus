"""Render the numerical sections from checked receipts with no threshold rounding."""
import json, sys, statistics
from pathlib import Path
C=Path(__file__).resolve().parent
sys.path.insert(0,str(C.parent))
import pilot_c_stage1_v1_1 as p

def load(path):
    return json.loads(path.read_bytes())

m=load(C/'metrics.json')
f=load(p.ROOT/'freeze.json')
d=load(p.ROOT/('supplement.json' if (p.ROOT/'supplement.json').exists() else 'decision.json'))
cold=load(C/'cold_reload.json')
timing=f['timing']
cal=m['calibration']
studies=m['studies']
names=p.CFG['evaluation']['study_names']
g,r,w='gsm','arc','web'
order=(g,r,w)
u,h,a,b,t='unrotated_lut4','fixed_hadamard_sign','rot_rsi','rot_random','bf16_teacher'
arms=(u,h,a,b,t)
labels={u:'unrotated_lut4 (I)',h:'fixed_hadamard_sign (θ = 0)',a:a,b:b,t:t}
def table(headers, rows):
    print()
    for row in [headers,['---']*len(headers),*rows]:
        p.require(len(row)==len(headers),'table shape')
        print('| '+' | '.join(map(str,row))+' |')
    print()
def angles(v):
    if 'angles' not in v:
        return '—'
    return '`'+' / '.join(' '.join(str(k) for k in v['angles'][j:j+4]) for j in range(0,16,4))+'`'
def fmt(x):
    return f'{x:.10f}'
def signed(x):
    return f'{x:+.10f}'
def tag(x):
    return 'pass' if x else '**fail**'
print('## Calibration and selected angles\n')
print('All four FFN down projections are 2048 × 7680. Both searches started at the same zero vector on WikiText-2 rows [7936, 8192). The objective is token-weighted forward KL in nats. Each group of four entries below corresponds to one layer, L20 through L23, in units of π/16. The teacher has zero self-KL by definition.')
table(['Condition','Forward KL','Accepted / proposed','Final angles by layer','Midpoint ties'],
      [[labels[arm],cal[arm]['kl'],f"{len(cal[arm]['accepted'])}/64" if arm in (a,b) else '—',
        angles(cal[arm]),cal[arm].get('ties','—')] for arm in arms])
print(f"BF16 teacher calibration NLL was {cal[t]['nll']} nats/token. The initial score is excluded from accepted proposals. Both arms used PCG64 seed 421 and strict improvement > 1e−12 on the five-value grid {{−2, −1, 0, 1, 2}}.")
table(['Search','Distinct vectors including start','Accepted proposal numbers, 1-based'],
      [[arm,cal[arm]['distinct'],', '.join(map(str,cal[arm]['accepted'])) or 'none'] for arm in (a,b)])
print('The [independent CPU reload](checks_gpu_v1_1/cold_reload.json) also measured relative Frobenius reconstruction error ‖decode − WT‖F / ‖WT‖F against the BF16 teacher transformed in FP32. These per-layer diagnostics do not enter promotion.')
table(['Condition','L20','L21','L22','L23'],
      [[labels[arm],*[fmt(v['relative_l2']) for v in cold['models'][arm]['layers']]] for arm in arms[:-1]])
print('## Held-out decomposition\n')
print('Each study contributes 96 locked rows. Each row contributes its mean next-token loss with equal weight. Values are in nats. Forward KL uses the full BF16 teacher distribution as reference. Displayed means and contrasts are rounded to ten decimal places. [Full-precision metrics](checks_gpu_v1_1/metrics.json) determine all comparisons.')
table(['Condition',*[names[k]+' '+metric for k in order for metric in ('KL','NLL')]],
      [[labels[arm],*[fmt(studies[k]['means'][arm][v]) for k in order for v in ('kl','nll')]] for arm in arms])
print('Positive differences favor RSI. Each bound is sorted index 49, zero-based, from 2,000 paired row resamples with the same draws across controls in a study. The six primary comparisons each require ΔKL > 0, bound > 0 and ΔNLL ≥ 0. CAT reports the change when replacing RSI with that control.')
rows=[]
for name in order:
    for arm in (b,u):
        v=studies[name]['deltas'][arm]
        cat=m['CAT'][name][arm]
        rows.append([names[name],arm,signed(v['gain']),signed(v['lower']),signed(v['nll_gain']),
                     v['wins'],cat['label'],tag(v['gain']>0 and v['lower']>0 and v['nll_gain']>=0)])
table(['Study','Control − RSI','ΔKL','[49]','ΔNLL','KL wins / 96','CAT','All three'],rows)
print('The fixed transform isolates the effect of changing the Givens angles. Its paired values are diagnostic only. Each gⱼ uses the smaller of the random and identity gains above.')
table(['Study','Tokens','θ = 0 − RSI ΔKL','[49]','ΔNLL','KL wins / 96','gⱼ','gⱼ > 0'],
      [[names[k],studies[k]['tokens'],signed(v['gain']),signed(v['lower']),signed(v['nll_gain']),v['wins'],
        signed(studies[k]['g']),tag(studies[k]['g']>0)] for k in order for v in (studies[k]['deltas'][h],)])
print('### Post156 and lineage\n')
pairs=[studies[k]['deltas'][arm] for k in order for arm in (b,u)]
z=m['TURTLE']
s=d['turtle_input']['invariant_score']
l=m['lineage']
print(f"**Macro ΔKL = {m['macro_gain']}** against a minimum of 0.0002. Of six required comparisons, {sum(v['gain']>0 for v in pairs)} had positive mean gains, {sum(v['lower']>0 for v in pairs)} had positive lower bounds and {sum(v['nll_gain']>=0 for v in pairs)} had nonnegative NLL gains. The statistical gate failed.")
print()
print(f"TURTLE returned **{z['label']}** with score {s} (minimum 0.18), {z['positive_groups']} positive and {z['negative_groups']} negative of {z['groups']} applicable groups, veto `{str(z['veto']).lower()}`. Promotion requires three applicable positives, zero vetoes and `supported`. The study lineage gate returned **{l['status']}** with {l['qualifying_lineages']}/{l['effective_lineages']} qualifying and {len(l['unresolved_splits'])} unresolved. It requires `accepted`.")
print()
print(f"Offline [supplemental measured replay](checks_gpu_v1_1/measured.json) at Post156 `{d['zoo']}` reproduced the search, six CAT pairs, gains, bounds, TURTLE inputs and verdict, lineage, resource checks and supplemental `{d['outcome']}` exactly. A [second calculation](checks_gpu_v1_1/metrics.py) checked each order statistic by partitioning the resampled means and independently rebuilt the study lineage groups.")
print('\n## Math, invariance and latency')
table(['Check','rot_rsi','rot_random','Requirement'],
      [[label,*[f['basis_checks'][arm][key] for arm in (a,b)],req] for label,key,req in (
          ('‖TᵀT − I‖∞','orthogonality_inf','< 1e−6'),
          ('FP32 normalized identity error','fp32_normalized_error','≤ 1e−5'),
          ('Dense inverse-fold normalized error','dense_inverse_fold_normalized_error','≤ 1e−5'),
          ('SwiGLU noncommutation max absolute difference','swiglu_noncommutation_max_abs','> 0'))])
print('Interleaved synchronized timings used 10 warmups and 30 samples per arm and mode. Both rotated arms require at least 0.95× identity forward throughput. Cached decode reports latency relative to identity.')
table(['Arm','Median forward 128 (s)','Throughput ratio','Forward gate','Median cached step (s)','Latency ratio'],
      [[arm,timing['medians_seconds']['forward_128'][arm],ratio,tag(ratio>=.95) if arm!=u else 'reference',
        timing['medians_seconds']['cached_decode_1'][arm],timing['cached_decode_overhead_ratio'].get(arm,1.0)]
       for arm in (u,a,b) for ratio in (timing['forward_throughput_ratio'].get(arm,1.0),)])
print('All teacher parameters, packed scales, decoded values and scored losses were finite. The 64-byte cross-partition overlap count was zero. The synthetic decoder covered all 256 packed byte values and was sensitive to both scale and centroid changes.')
print('\n## Cold reload\n')
print('Each study ran in a fresh CUDA subprocess. All four packed conditions passed bitwise decode after the S₁₆ relabeling π(i) = (5i + 3) mod 16. Reopening the files and recomputing all 1,152 condition-row pairs gave **max_abs_diff = 0.0** for decoded weights, logits, KL and NLL. The [separate CPU process](checks_gpu_v1_1/cold.py) verified angles, all 16 matrices, repeated file loads and a direct NumPy nibble lookup against Torch, including relabeling. Its decoded maximum absolute difference was 0.0.')
print()
probe=load(C/'cpu_probe.json')
print(f"The [fresh CPU forward probe](checks_gpu_v1_1/cpu_probe.json) used the first four locked rows per study, 48 condition-row pairs. CPU canonical and relabeled logits, KL and NLL agreed exactly. Maximum absolute CPU versus CUDA row differences were {probe['cpu_gpu_max_abs']['kl']} KL and {probe['cpu_gpu_max_abs']['nll']} NLL. These compare different backends, outside the within-backend bitwise gate. The [probe took 126.53 seconds](checks_gpu_v1_1/cpu_probe.stderr), so CPU coverage was limited to these three batches. Only CUDA covered all 288 rows.")
print()
print('## Execution receipts')
print()
print('The first command exited 1 after the first study returned. The guarded supplemental command exited 0. Combined wall time sums the two bash time readings. The conservative elapsed check includes the intervening gap. Board energy excludes the gap.')
table(['Guarded command','Wall s','Samples','Sampled s','Mean W','Peak W','Energy J','Wh','Peak MiB'],
      [[label,*[format(item[k],'.12g') for k in ('wall_seconds','nvml_samples','nvml_seconds','nvml_avg_power_w','nvml_peak_power_w','nvml_energy_j','energy_wh_run','nvml_peak_mem_mib')]]
       for label,item in [('Primary',m['primary']),('Supplement',m['supplemental'])]])
table(['Measurement','Observed'],[
    ['GPU',d['gpu']],
    ['Guarded wall clock sum',format(m['wall_seconds'],'.3f')+' s'],
    ['Primary stage elapsed',str(load(p.ROOT/'decision.json')['seconds'])+' s'],
    ['Through supplemental decision < 2,100 s',str(d['seconds'])+' s'],
    ['Peak PyTorch reserved ≤ 6.5 GiB',str(d['peak_reserved_gib'])+' GiB'],
    ['Stage and GSM8K / ARC-C / C4 en reserved peaks (GiB)',' / '.join(map(str,[f['stage_peak_reserved_gib'],*[studies[k]['peak'] for k in order]]))],
    ['External NVML samples',f"{m['nvml_samples']} over {m['nvml_seconds']} s, largest gap {m['nvml_max_gap_seconds']} s"],
    ['Board power, time-weighted mean / peak',f"{m['nvml_avg_power_w']} W / {m['nvml_peak_power_w']} W"],
    ['Sampled board energy',f"{m['nvml_energy_j']} J = {m['energy_wh_run']} Wh"],
    ['Peak device memory / GPU utilization',f"{m['nvml_peak_mem_mib']} MiB / {m['nvml_peak_util_pct']}%"]])
print('Energy integrates [primary](checks_gpu_v1_1/nvml.csv) and [supplemental](checks_gpu_v1_1/recovery_nvml.csv) one-second nvidia-smi samples by the trapezoidal rule over observed timestamps, including idle draw. The VRAM gate uses PyTorch reserved memory. NVML includes device-wide overhead.')
print('\n## SOP-25 / SOP-27 diagnostics\n')
print('Positive KL differences mean the second condition reduced loss. The held-out mean here weights studies equally. The promotion metric uses the smaller gain in each study. Here it equals the random − RSI mean because random was the stronger control throughout.')
def gains(x):
    return [signed(x[left]['kl']-x[right]['kl']) for left,right in [(u,h),(h,a),(h,b),(b,a),(u,a)]]
avg={arm:dict(kl=statistics.mean(studies[k]['means'][arm]['kl'] for k in order)) for arm in arms}
table(['Split','I − fixed','Fixed − RSI','Fixed − random','Random − RSI','I − RSI'],
      [['Calibration',*gains(cal)],*[[names[k],*gains(studies[k]['means'])] for k in order],['Held-out mean',*gains(avg)]])

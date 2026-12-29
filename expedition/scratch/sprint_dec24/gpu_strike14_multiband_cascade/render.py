import json,statistics
from pathlib import Path
root=Path(__file__).resolve().parent
out=root/'deliverable/results'
r=json.loads((out/'cascade.json').read_text())
a=json.loads((out/'audit.json').read_text())
q=r['quality']
b=r['best']
o=q['eval_ood']
i=q['eval_in']
p=r['paired_median_pct']
l=r['local']
def pct(v):
    return f'{v*100:.4f}%'
def verdict(ok):
    return "PASS" if ok else "FAIL"
if a['K1'] and a['K2'] and a['speed_ok']:
    raise ValueError('review release eligibility')
lines=[]
add=lines.append
add('# Dory group calibration | NO_RELEASE')
add('')
add(f'Arm {b} cut GSM8K KL by {a["ood_reduction_pct"]:.4f}% and improved {a["wins"]}/8 windows. GSM8K perplexity rose from 5.130874 to 5.140983. Folding the final norm reduced it to 5.140313, still above the 5.107906 limit. No checkpoint was written.')
add('')
add('## Held-out scores')
add('')
add('PPL scores the target text. Forward KL compares the teacher distribution with the model in nats. Top-1 is agreement with the teacher in percent. Each split has 2,048 targets.')
add('')
add('| Arm | WikiText-2 PPL | KL | Top-1 | GSM8K PPL | KL | Top-1 | ARC KL |')
add('|---|---:|---:|---:|---:|---:|---:|---:|')
for name,key in [('A Original','raw'),('B Output scalar','cascade'),('1 All scalar','1'),('2 Joint scalar','2'),('3 Group','3'),('4 Group + norm','4'),('5 Shuffled','5')]:
    add('| '+name+' | '+' | '.join(str(row[key][m]) for row in (i,o) for m in ('ppl','kl','top1_pct'))+' | '+str(q['arc'][key]['kl'])+' |')
add('')
add(f'The affine control scored {i["diag_affine"]["ppl"]} and {o["diag_affine"]["ppl"]} PPL on WikiText-2 and GSM8K. The two baselines and this control reproduced all archived window scores.')
add('')
add('| Gate | Result | Evidence |')
add('|---|---|---|')
add(f'| K-1 | {verdict(a["K1"])} | Only GSM8K PPL missed. Top-1 agreement rose and the shuffled gains worsened KL on both tests. |')
add(f'| K-2 | {verdict(a["K2"])} | Arm 3 minus B on GSM8K KL was {o["3"]["kl"]-o["cascade"]["kl"]:+.9f}. Median residual changed by {100*(l["median_after"]-l["median_before"]):+.4f} percentage points. |')
add(f'| K-3 | Incomplete | 0 extra bytes. Median speed change {p:+.4f}% against a ±1% limit. RAM reload gave max_logit_diff = 0.0 on both splits. K-1 blocked disk staging. |')
add('| K-4 | PASS | Seven tests in each of three Python modes. Both prose checks and the file manifest passed. |')
add('')
add('## Calibration on 2,048 WikiText-2 train tokens')
add('')
add('Dory has 231 mixer projections. The MLP has up and down with squared ReLU. Linear attention includes z, a and b gates. The joint fit holds four loop entries fixed for one sweep and then reruns the recurrence. Values below are relative root mean squared errors at layer 38.')
add('')
add('| Arm | Pass 1 | Pass 2 | Pass 3 | Pass 4 |')
add('|---|---:|---:|---:|---:|')
for k,rows in r['trajectory'].items():
    add('| '+('A' if k=='raw' else k)+' | '+' | '.join(pct(v) for idx,_,v in rows if idx==38)+' |')
add('')
add(f'On the first teacher input to each layer, the median error left after optimal scalar correction went from {pct(l["median_before"])} to {pct(l["median_after"])} of the original squared error across {l["rows"]:,} channels. The pooled reduction was {pct(l["pooled_removed"])}.')
add('')
add('The group fit reduced local validation error by the percentages below relative to the best scalar grid choice. These are separate local measurements. They cannot assign changes in final KL to each projection.')
add('')
add(', '.join(k.replace('_proj','')+' '+format(v['reductions_pct']['vs_scalar_grid'],'.3f')+'%' for k,v in sorted(a['by_type'].items())))
add('')
add('## Alternating decode pairs')
add('')
add('CUDA events timed 64 greedy tokens per run after eight warmups. NVML measured GPU board power. Each energy row covers 256 timed tokens.')
add('')
add('| Arm | Pair 1 tok/s | Pair 2 | Pair 3 | Pair 4 | nvml_avg_power_w | energy_j_per_tok | energy_tok_per_j | energy_wh_run |')
add('|---|---:|---:|---:|---:|---:|---:|---:|---:|')
for k,v in r['by_arm'].items():
    add('| '+('A' if k=='raw' else k)+' | '+' | '.join(f'{s:.6f}' for s in a['event_tps'][k]+[v[f] for f in ('nvml_avg_power_w','energy_j_per_tok','energy_tok_per_j','energy_wh_run')])+' |')
add('')
add('Both guarded runs ended with zero PyTorch bytes allocated. The GPU reported '+ ' and '.join((out/f'{k}.post_exit_mib').read_text().strip()+' MiB' for k in ('baseline','cascade'))+' after exit. All original model and teacher file hashes matched.')
add('')
add('The [reproduction guide](deliverable/README.md) describes the split hashes, fit, null and tests. [Full measurements](deliverable/results/cascade.json) include all windows and power intervals.')
(root/'ASTRA_GPU_STRIKE14_REPORT.md').write_text('\n'.join(lines)+'\n')

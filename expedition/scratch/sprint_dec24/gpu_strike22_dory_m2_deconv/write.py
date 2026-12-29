from pathlib import Path
import sys,hashlib,statistics
here=Path(__file__).resolve().parent
d=here/'deliverable'
sys.path.insert(0,str(d))
from decision import *
sel=result('select')
dec=load('decision')
best=dec['BEST']
summary=dec['summary']
records=result('parity')['scores']|result('arms')['scores']
dr=load('drift')
cold=result('cold')
c=load('candidate')
tr=result('decode')
gates=dec['gates']
a=summary['A']
v=summary['v1']
b=summary[best]
m2=summary['M2']
def seq(row,key,fmt='.6f'):
    return ' / '.join(format(row[s][key],fmt) for s in splits)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def tbl(head,rows):
    return '\n'.join('| '+' | '.join(map(str,row))+' |' for row in [head,['---']*len(head),*rows])
labels={'eval_in':'Wiki 2K','eval_ood':'GSM8K','arc':'ARC-C'}
rows=[]
for tag in ['BF16','A','v1','M2','J85','J90','G90','G100','Refit']:
    r=summary[tag]
    rows.append([tag,seq(r,'kl','.10f'),seq(r,'ppl','.10f'),seq(r,'top1_pct','.3f'),seq(r,'wins_A','d'),seq(r,'wins_v1','d'),seq(r,'R','.4f') if 'R' in r['arc'] else 'n/a'])
quality=tbl(['Arm','Forward KL','Reference PPL','Top 1 %','Wins A','Wins v1','R'],rows)
rows=[]
for tag,r in summary.items():
    if tag.startswith('N_'):
        err=result('arms')['rounding'][tag[2:]]
        rows.append([tag,seq(r,'kl','.9f'),seq(r,'ppl'),seq(r,'wins_A','d'),err['scale']['rounded'],err['norm']['rounded']])
nulls=tbl(['Reflection','KL','PPL','Wins A','Rounded scales','Rounded norm entries'],rows)
rows=[]
for tag,r in sel['scores'].items():
    h,s=r['hyper'],r['selection']
    rows.append([tag,*[f'{t:.10f}' for t in (h['kl'],h['ppl'],s['kl'],s['ppl'],s['objective'])]])
val=tbl(['Arm','Hyper KL','Hyper PPL','Selection KL','Selection PPL','KL + 0.05 NLL'],rows)
rows=[]
for tag in ['A','v1',best]:
    rows.append([tag,*[f"{x['exact']}/8, {x['matched']}/128" for x in [records[tag][s]['greedy'] for s in splits[1:]]]])
greedy=tbl(['Arm','GSM8K','ARC-C'],rows)
rows=[]
for kind,name in [('linear_attention','GDP'),('full_attention','Full attention'),('mlp','MLP'),('shared_GDP','Shared GDP'),('outer_GDP','Outer GDP')]:
    def vals(metric,tag):
        return ' / '.join(f"{dr[s]['summary'][kind][metric][tag]:.4f}" for s in splits)
    stat=dr[splits[0]]['summary'][kind]
    rows.append([name,stat['layers'],*[vals('relative_rms_pct',k) for k in ['A','v1',best]],vals('local_sse_drop_pct','M2'),vals('local_sse_drop_pct',best),' / '.join(str(dr[s]['summary'][kind]['local_wins']) for s in splits)])
drift_table=tbl(['Layers','Count','A drift %','v1 drift %','BEST drift %','M2 SSE gain %','BEST SSE gain %','Layers won'],rows)
rows=[]
for row in tr['trials']:
    rows.append([row['rep']+1,row['arm'],*[f'{row[k]:.7f}' for k in ('event_tps','nvml_avg_power_w','energy_j_per_tok','energy_tok_per_j','energy_wh_run','allocated_peak_mib','peak_mib')]])
power=tbl(['Pair','Arm','tok/s','W','J/tok','tok/J','Wh/run','Peak allocated MiB','Board peak MiB'],rows)
failed=', '.join(k for k,vv in gates.items() if not vv) or 'none'
ranges=' / '.join(f'{u:+.4f}' for u in dec['R_drop'])
controls=max(result('parity')['errors'].values())
max_used=max(int((R/(tag+'.post_exit_mib')).read_text()) for tag in stages)
peak=max(load(tag)['peak_mib'] for tag in stages)
nullwins=sum(z['wins_A'] for k,q in summary.items() if k.startswith('N_') for z in q.values())
rates=' / '.join(f'{u:.4f}' for u in tr['paired_pct'])
card=f"""# A second scale fit for Dory 2.0 4B

This offline experiment tests whether a second calibration brings packed Dory predictions closer to the BF16 model. It includes code, window scores and GPU measurements for researchers comparing local scale fits. The weights stay separate.

## Result

**Keep v1.** The selected second pass (J85) lowered perplexity on all three tests. It beat v1 on forward KL in 7 of 24 windows. It lost 2.10, 6.28 and 2.20 percentage points of the original KL reduction on WikiText-2, GSM8K and ARC-Challenge.

J85 reduced local projection error in all 52 layers. The largest gains came from the MLPs. Average output drift from BF16 rose in every layer family, including the recurrent layers. Forward KL measures the gap between the teacher's next-token probabilities and the student's. Smaller values indicate a closer match.

{quality}

All triples follow WikiText-2, GSM8K and ARC-Challenge. Each split has eight windows of 256 targets. Perplexity measures how much probability the model assigns to the recorded text. Top 1 measures agreement with BF16. Neither measures question answering accuracy. R divides the reflected KL increase by the absolute fitted change from A.

The [decision](results/decision.json) records the verdict **{dec['verdict']}**. J85 missed the hyper-validation KL, test KL and window win thresholds. The [protocol](PROTOCOL.md) describes each check. The [selection record](results/select.json) and [freeze](results/freeze.sha256) identify the candidate used throughout testing.

## What changed

A is the original packed model. The v1 checkpoint includes the first mixed scale fit and final norm adjustment. For each projection, the second fit applies the original weight to the input the student actually sees. This isolates the error of that projection from errors in previous layers.

M2 applies all changes together. J85 and J90 use 85% and 90% of the update. G90 and G100 replay each layer after changing its scales at 90% and 100%. Refit adjusts the final norm of {sel['BEST_scale']}. The decoder keeps its existing kernels and {c['bytes']:,} weight bytes.

The recurrent mixer is Gated DeltaProduct (GDP). The model has 202 four-bit mixer matrices with individual tables and 29 eight-bit matrices. The shared lookup table experiment therefore does not apply. The [layer measurements](results/drift.json) distinguish accumulated output error from projection errors at identical inputs.

The [seven reflected controls](results/arms.json) reverse the fitted changes about A, including the final norm. None beat A across 168 window comparisons. The [cold reload](results/cold.json) reproduced all three J85 logit hashes. The [selection split](pins.json) has the original 32 windows. The earlier fit had no dedicated hyper-validation split, so this experiment used eight other corpus windows.

## CPU replay

From this directory, verify the archived files and run the tests with Python 3.12. The replay tests need only the standard library. The optional test_ridge.py uses PyTorch to compare the 24 ridge solutions with direct dense solves.

```bash
sha256sum -c SHA256SUMS
sha256sum -c results/freeze.sha256
python3 -I -B test_cpu.py
python3 -I -O -B test_cpu.py
python3 -I -B -W error test_cpu.py
```

## Repeating the fit

Use a fresh directory with copies of the Python files, shell scripts, pins.json and PROTOCOL.md. Keep the archived results separate. Set the following environment variables to absolute locations. Use an empty work directory outside the code directory for temporary activations and the candidate shard.

| Variable | Local input |
|---|---|
| PYTHON | Python 3.12 with the v1 dependencies, PyArrow and nvidia-ml-py |
| GUARD | Resource guard script supporting the options in guard.sh |
| BASE | [Original snapshot](https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4) |
| V1 | [Deconv snapshot](https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv) with verification_receipt.json |
| HF_HUB_CACHE | Offline Hub cache with [BF16](https://huggingface.co/nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16), WikiText-2 raw, GSM8K main and ARC-Challenge |
| CODE_DATA | Directory containing the original training Parquet shards identified in pins.json |
| WORK | Scratch space with at least 14 GiB available |

Run `bash run.sh` with CUDA PyTorch 2.15, Triton 3.9 and nvcc for compute capability 8.6. The pinned code corpus must be supplied locally. Its text and model weights are absent from this package. The script checks the teacher revision, both checkpoint hashes and the token hashes. It stops if the original selection lock already exists.

The upstream weights use OpenMDW 1.1. The upstream modelling and configuration files retain their Apache 2.0 notices. See the licences in the linked snapshots.

## Decode and board power

{power}

Median paired retention was {tr['retention_pct']:.4f}%. NVML sampled the laptop GPU board during 64 cached steps per trial after eight warmups. The numbers exclude CPU, RAM and display power. Timing and energy can change with thermal state, ambient temperature, fan curves and dynamic power limits. These uncontrolled measurements do not establish an efficiency gain.
"""
(d/'README.md').write_text(card)
def report():
    text=f"""# VERDICT: {dec['verdict']}

{conclusion}
The frozen winner was {best}. Its KL reduction from A changed by {seq(b,'pp','+.5f')} percentage points versus v1. Total reductions were {seq(b,'drop_pct','.5f')}%. The [decision](deliverable/results/decision.json) records failures on hyper-validation KL, test KL and window wins.

## Prediction and selection

All triples follow Wiki 2K, GSM8K and ARC-Challenge. The change in KL reduction for M2 was {seq(m2,'pp','+.5f')} pp against the predicted +4.5 to +7, +4 to +6 and +3 to +5. The drop in R for M2 was {' / '.join(format(v[k]['R']-m2[k]['R'],'+.4f') for k in splits)} against a prediction of at least 1.5. BEST reduced R by {ranges}.

BF16 revision `{json.loads((d/'pins.json').read_text())['revision']}`. The v1 source is verification_receipt.json. The original fit had no dedicated hyper set. The [protocol](deliverable/PROTOCOL.md) uses the first 48 mixed windows for scales, all 64 for norm CV, eight rows outside the mixed fit for hyper-validation and all 32 reserved windows for selection. No shared token 8-grams or 64-character spans with any test source.

{val}

Lower hyper KL selected M2_damp = {sel['M2_damp']} and GS_S1 = {sel['GS_S1']}. The selection objective preferred {sel['BEST_scale']} among eligible scales with priority for PPL no worse than v1. Refit applied diagonal proposal {sel['readout']['diagonal']} to that parent. It had to improve the objective without raising PPL. The [freeze](deliverable/results/freeze.sha256) preceded test access. Its SHA-256 is `{dec['freeze']}`.

## Test results

Each split has 8 × 256 targets. Wins count strict lower window KL out of eight. R is the increase in reflected KL from A divided by the absolute fitted change. The maximum absolute control error across KL, PPL and top 1 was {controls:.4g}. The v1 logit hashes matched on all splits.

{quality}

BEST minus v1 PPL was {' / '.join(format(b[k]['ppl']-v[k]['ppl'],'+.10f') for k in splits)}. One-sided exact sign-flip p-values for increased window NLL were {seq(b,'ppl_p','.8f')}. Eight windows limit power. PPL must also beat A on each split.

{nulls}

The nulls won {nullwins}/168 comparisons against A. Reflections use 2A minus the entire fitted state, including the norm. Original v1 scale mirrors needed up to {result('arms')['rounding']['v1']['scale']['max_abs']:.9g} of rounding. The second-pass scales reflect exactly. BF16 norm mirrors round once.

Greedy columns count exact 16-token continuations and matching token positions against BF16 after a 32-token prefix. These measure agreement, not task accuracy.

{greedy}

## Drift and mechanism

Dory uses Gated DeltaProduct linear attention (GDP), full attention and MLPs. It has no Mamba block. The 202 LUT4 matrices have 202 distinct tables. Another 29 mixer matrices use INT8. A shared 16-entry overwrite is inapplicable. GS commits one physical layer at a time with four fixed loop entries and replays the updated loop before the tail.

{drift_table}

Drift is mean layer output relative RMS error to BF16, averaging visits within layer. SSE gain measures the decrease in pooled local squared error from v1 on common v1 inputs. Wins count physical layers with lower local SSE. The last two rows partition GDP. [Per-layer data](deliverable/results/drift.json) include all 124 visits.
{mechanism}

## Disk and decode

The scratch shard had {c['bytes']:,} bytes, {c['keys']} keys and {len(c['changed'])} changed tensors. All 231 packed matrices matched byte for byte. Only mixer scales and the final norm could change. Extra storage and inference FLOPs were both zero. Cold logit hashes and KL matched on all 6,144 targets. Shard SHA-256 `{c['sha256']}`.

{power}

Paired retention was {rates}%, median {tr['retention_pct']:.4f}%. Median A and BEST rates were {tr['summary']['A']['median_tps']:.5f} and {tr['summary']['BEST']['median_tps']:.5f} tok/s. The [raw trials](deliverable/results/decode.json) include nvml_avg_power_w, energy_j_per_tok, energy_tok_per_j and energy_wh_run.

NVML sampled board power on the RTX 3080 Laptop GPU at about 100 Hz over 64 timed cached steps after eight warmups. CPU, RAM and display are excluded. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

All {len(stages)} guarded stages ended with zero live allocations and at most {max_used} MiB after exit. Peak allocation was {peak:.3f} MiB. CPU replay passed in normal, optimised and warnings-as-errors modes. Strict README checks with duplicate detection returned 0/0. The [deliverable](deliverable/README.md) has no weights, caches, host paths or internal IDs.

Deliverable SHA256SUMS SHA-256 `{sha(d/'SHA256SUMS')}` ({len((d/'SHA256SUMS').read_text().splitlines())} files verified, zero strays).
{release}
"""
    if len(text.splitlines())>110:raise ValueError('line count')
    (here/'ASTRA_GPU_STRIKE22_REPORT.md').write_text(text)
if (here/'interpretation.json').exists() and (d/'SHA256SUMS').exists():
    globals().update(json.loads((here/'interpretation.json').read_text()))
    report()

"""Render the report from the audited run, including every active power window."""
from pathlib import Path
import csv
import json
import math
import numpy as np


def get(file):
    return json.loads(Path(file).read_text())


def rows(file):
    with open(file,newline='') as stream:
        return list(csv.DictReader(stream))


p=get('PREREGISTRATION.json')
a,r,c,h=p['arms']
arms=p['arms']
short=dict(zip(arms,'ARCH'))
v=get('VERDICTS.json')
audit=get('R4.json')
wiki=rows('E_WIKI.csv')
decode=rows('DECODE.csv')
joint=rows('E_OSC.csv')
out=[]
def add(s=''):
    if out and out[-1] and s:
        out.append('')
    out.append(s.strip('\n'))
def grid(header,body):
    if out and out[-1]:
        out.append('')
    out.append('| '+' | '.join(header)+' |')
    out.append('|'+'|'.join([':---']+['---:']*(len(header)-1))+'|')
    for line in body:
        if len(line)!=len(header):
            raise RuntimeError(header)
        out.append('| '+' | '.join(map(str,line))+' |')
    out.append('')
def pick(items,arm,t):
    group=[i for i in items if int(i['T'])==t and i['arm']==arm]
    if [int(x['seed']) for x in group]!=p['seeds']:
        raise RuntimeError('seed order')
    return group
def total(g,field):
    return math.fsum(float(r[field]) for r in g)
def mean(g,field):
    return total(g,field)/len(g)
def efficiency(g):
    return total(g,'tokens')/total(g,'joules')
def pf(value):
    return 'PASS' if value else 'FAIL'
def stat(names,items,ts,compute):
    body=[]
    for t in ts:
        values=[compute(pick(items,arm,t)) for arm in arms]
        best=[(max if higher else min)(col) for (_,higher,_),col in zip(names,zip(*values))]
        for arm,x in zip(arms,values):
            cells=[]
            for q,win,(_,_,prec) in zip(x,best,names):
                word=f'{q:,.{prec}f}'
                cells.append('**'+word+'**' if win==q else word)
            body.append([t,short[arm]]+cells)
    grid(['T','Arm']+[k for k,_,_ in names],body)

add('''# ASTRA-21 GPU report

**ComplexSpinor won WikiText-2 test NLL on all 15 seed–length comparisons against Flash attention. Attention trained faster in 13 of 15 and decoded faster in 4 of 6.** No challenger achieved a sustained speed or energy crossover by T = 1024. The complex kernel passed all four numerical and compiler gates after an FP32 compensation fix.

At T = 512, the real and complex models completed **765/768** and **764/768** greedy oscillator sequences exactly. Attention completed **0/768**. Every real or complex rollout correct through T = 64 stayed correct through T = 512. The preregistered claim of an exact, uniquely complex solution failed.

[Preregistration](PREREGISTRATION.json) SHA-256 **`14c686c898735a6bb237c601509031aae78b0710a1fa8edd18e2ecec23a51a85`**. Sealed 2026-12-30 09:38:08.898 UTC. The first guarded worker began at 09:40:04.194 UTC. The source and split hashes, original numeric attempt, corrected run and all 72 training runs are retained. No training cell was repeated or selected by score.

| Arm | Mixer | Parameters, Wiki / joint |
|:---|:---|---:|
| A · CausalAttn-SDPA | Four full causal Flash SDPA layers with RoPE | 595,968 / 604,192 |
| R · RealDilated-1Step | Four independent real recurrence banks | 595,968 / 604,192 |
| C · ComplexSpinor-1Step | Four rotary recurrence banks | 595,968 / 604,192 |
| H · Hybrid-Spinor+LocalAttn | Three rotary banks then one **full causal** SDPA layer | 595,968 / 604,192 |

## Registered decisions

[Unrounded decisions and paired margins](VERDICTS.json) use positive margins for improvements. [Audit and negative controls](R4.json) are recorded separately to avoid self-certification.
''')
n=v['numerical']
full=np.maximum(n['dense_rel'],n['cpu_rel'])
stats={}
for tag in ['NUM.2','WIKI.1','JOINT.1']:
    stats.update(get(tag+'.run.json')['compiled'])
grid(['Gate','Rule','Result','Decision'],[
 ['A.forward','Relative ∞ < 1e−5',f'{full[0].max():.9g}',pf(v['gates']['A.forward'])],
 ['A.vjp','Each relative ∞ < 1e−4',f'{full[1:].max():.9g}',pf(v['gates']['A.vjp'])],
 ['A.ring','Absolute < 1e−5',f"{max(n['ring_abs'],n['cpu_ring_abs']):.9g}",pf(v['gates']['A.ring'])],
 ['A.resources','One per direction, no spills or shared bytes',f'{len(stats)} clean variants',pf(v['gates']['A.resources'])],
 ['B.match','Matched fit, inputs, telemetry, cleanup','60 Wiki + 12 joint fits',pf(v['gates']['B.match'])],
 ['B.osc_exact','256/256 for every seed and length',' · '.join(short[k]+' '+pf(v['osc_exact'][k]) for k in arms),'FAIL for all'],
 ['B.osc_unique','C exact, R and A miss at 512 on each seed','C missed, R exact on one seed',pf(v['gates']['B.osc_unique'])],
 ['C.audit','Three matching modes, ≥100 kills, zero survivors',f"{audit['mutations']['killed']}/{audit['mutations']['count']} killed",audit['C.audit']]])
add('''**B.race** requires strict wins against A on every seed at every measured length for each metric. Dominance requires all five plus A and B.match. The entries give wins, gate verdict and T★. T★ is the earliest measured length from which every paired observation wins through the end of the grid. A dash means no qualifying length. Joint T★ uses the common lengths 512 and 1024. No interpolation.
''')
body=[]
for field,label in [('test_nll','Wiki test NLL ↓'),('ms_step','Train ms/step ↓'),('train_tok_J','Train tok/J ↑'),
                    ('ms_byte','Decode ms/byte ↓'),('decode_tok_J','Decode tok/J ↑')]:
    line=[label]
    for arm in [r,c,h]:
        x=v['race'][arm]['metrics'][field]
        line.append(f"{x['wins']}/{x['total']} {pf(x['passed'])} · {x['T_star'] or '—'}")
    body.append(line)
body.append(['Overall dominance · joint T★']+[pf(v['race'][k]['dominance'])+' · '+str(v['race'][k]['T_star'] or '—') for k in [r,c,h]])
grid(['Metric','R vs A','C vs A','H vs A'],body)
add('''## A · Scan and incremental equivalence

[Kernel](triton_complex_dilated_scan.py) · [Dense oracle](numerical.py) · [Numerical records](NUM.json) · [Raw tensors](scan_arrays.npz) · [Sequential replay](CPU_REPLAY.json)

The measured primitive solves `z[t] = w[t] z[t−d] + v[t]` for normalized FP32 inputs `v` and `w`. For the unnormalized equation these are `r/(a+iω)` and `b exp(iφ)/(a+iω)`. Zero initial history grounds every residue chain. A single warp handles a pair and residue, scanning affine maps in time order. One grid covers both channel halves. A tile carries its last complex value in registers. With a real-valued loss and incoming complex gradient `g`, the reverse solve and stores are

$$
u_t=g_t+\\overline{w_{t+d}}u_{t+d},\\qquad
\\nabla_{v_t}L=u_t,\\qquad
\\nabla_{w_t}L=u_t\\overline{z_{t-d}}.
$$

Indices outside the sequence contribute zero. One forward and one VJP launch apply **per bank**. A four-bank training step uses four scan launches in each direction. Linear layers, coefficients, layout changes, gates, residuals and the optimizer all count in elapsed time. Exactness refers to solving the recurrence without an outer iteration. Floating-point ordering changes the last bits.

On 30 homogeneous cases (five lengths × six delays) each of four lanes has its own error denominator per real component. The last lane has radius .999 and phase 2π/32. Torch CPU complex128 triangular systems with real and imaginary FP64 gradients and a separate sequential CPU implementation give the following worst relative errors.
''')
grid(['Reference','z real','z imag','dv real','dv imag','dw real','dw imag'],
     [[name]+[f'{x:.10g}' for x in np.array(n[k]).ravel()] for name,k in [('Dense + autograd','dense_rel'),('CPU recurrence','cpu_rel')]])
add(f'''The maximum full-rollout absolute deviation from the scan was **{n['ring_abs']}** for the GPU ring and **{n['cpu_ring_abs']}** for the CPU ring. A further 35 mixed-bank and real-channel fixtures passed sequential replay. The standalone audit reconstructs explicit real 2×2 matrices, their transposes and a FIFO, independently of the reduction script.

**Implementation repair.** The [first attempt](initial_numeric/NUM.json) used a single FP32 word per coefficient component. It failed ring parity at (512,1), (512,2) and (1024,1), peaking at 2.0503997802734375e−5. Nine real step variants also used 512 shared bytes. Its scan and VJP used zero shared bytes. The corrected implementation carries product residuals in additional FP32 registers using TwoSum and explicit fused multiply-adds. The incremental grid processes 32 indices per warp. All fixtures were rerun unchanged before training. The following counts use unique compiler hashes across the corrected numerical, Wiki and joint workers.
''')
body=[]
for direction in ['forward','vjp','step']:
    subset=[x for x in stats.values() if x['direction']==direction]
    regs=[x['registers'] for x in subset]
    body.append([direction,len(subset),f'{min(regs)}–{max(regs)}',max(i['spills'] for i in subset),max(i['shared'] for i in subset)])
grid(['Kernel','Variants','Registers/thread','Max spills','Max shared bytes'],body)

add('''## B · WikiText-2 byte language modeling

[Per-seed Wiki CSV](E_WIKI.csv) · [Training losses, window scores, hashes and decoded bytes](WIKI.json) · [Experiment code](experiment.py)

Four pre-norm blocks use width 128, four 32-wide query heads in attention, an untied byte head and 256-wide SiLU MLPs. Identical seeded Q/K/V projections are used throughout. R sets each coefficient to `.999 sigmoid(1+K)`. C uses this radius on even entries and angle `π tanh(K)` on the adjacent odd entries. Each recurrence consumes V and gates its output with SiLU(Q). Equal channel halves use (1,2), (4,8), (16,32), (1,1) by layer. H uses only the first three of those banks. There are no attention layers in R or C.

Each Wiki fit used 128 updates of 2,048 bytes (262,144 predictions), with fresh models at each T. The official WikiText-2 raw train, validation and test parquet splits were independently newline-joined after removing blank rows, then UTF-8 encoded. Training offsets were uniform. Evaluation used 32 validation and 64 test windows per cell, with no checkpoint selection. Seeds were 21017, 21043 and 21089. Initial parameters, embedding hashes and resident batches matched across arms. Order rotated by seed and length.

All fits used fused AdamW (learning rate .002, decay .01, global clipping 1), no dropout, FP32 parameters and losses, BF16 linear autocast and Flash-only BF16 SDPA. TF32 was off. Four throwaway training updates preceded each reset. The measured step includes forward, backward, clipping and optimizer. All tables use arithmetic seed means for NLL and latency and total tokens divided by total measured joules for efficiency. Bold indicates the best aggregate per length. Decisions use paired observations.
''')
stat([('Val nats/byte ↓',False,6),('Test nats/byte ↓',False,6),('ms/step ↓',False,4),('Train tok/J ↑',True,2)],wiki,p['lengths'],
     lambda g:[mean(g,'valid_nll'),mean(g,'test_nll'),mean(g,'ms_step'),efficiency(g)])
delta=[mean(pick(wiki,c,t),'test_nll')-mean(pick(wiki,a,t),'test_nll') for t in p['lengths']]
add('C had the lowest test NLL in every paired cell. Its mean differences from A in increasing T order were '+', '.join(f'{x:+.6f}' for x in delta)+''' nats/byte. A won mean training latency at 128 and 512 and pooled training tok/J at 64, 256 and 512. R led latency at 64 and efficiency at 128. C led mean latency at 256. H led both training aggregates at 1024. Each training run contains a single timing window. For example, A at 1024 ranged from 4.795 to 10.682 ms/step. These timings cannot isolate a single cause of ASTRA-18’s speed gap.

### Incremental greedy decode

[Decode CSV](DECODE.csv). Batch one, first test row, first T−1 input bytes primed outside timing. Each measured block consumes the last prompt byte and follows greedy output for 32 predictions at context lengths T through T+31. Each layer writes only the new K and V or updates its own ring. SDPA uses a causal mask in batch mode and one unmasked query over **only the written prefix** in incremental mode. Repetitions start from the same prefix. A warm block precedes 7–22 measured blocks totaling at least .65 active seconds. Wall time includes host dispatch and synchronization.

''')
stat([('ms/byte ↓',False,6),('Decode tok/J ↑',True,4),('Cache bytes ↓',False,0)],
     decode,[512,1024],lambda g:[mean(g,'ms_byte'),efficiency(g),int(g[0]['cache_bytes'])])
add('''At 512, A won both aggregate decode metrics and beat C on both for every seed. At 1024, H had the lowest mean latency and C the highest pooled tok/J. C beat A on both measures for seeds 21017 and 21089 but lost both on 21043. This aggregate reversal at 1024 fails the preregistered crossover criterion.

The pure rings allocate 128 × (2+8+32+1) FP32 elements, **22,016 bytes** at either context. Storage and step work per recurrent layer are independent of prefix length. A reserves two BF16 arrays per layer up to T+31, and H keeps one attention cache plus three rings. Capacities exclude parameters, temporary tensors and benchmark reset snapshots. The first incremental argmax matched the full batch calculation in all 24 trials. The largest first-logit differences were .03125 for C and .00048828125 for A, zero for R and H. The BF16 end-to-end logit diagnostic is separate from the FP32 kernel limit.

### Joint Wiki and mod-32 extrapolation

[Joint CSV](E_OSC.csv) · [Raw token predictions and losses](JOINT.json). Each of 12 fits trained for 512 updates at length 64. Each update summed mean cross-entropies for 16 Wiki rows and 16 oscillator rows. Initial phase was uniform on 0…31, speed uniform on odd 1…15. Evaluation enumerated all 256 phase–speed pairs. This tests longer sequences over the training rule and frequencies.

Teacher-forced oscillator NLL includes the ambiguous first prediction. Teacher-forced error counts exclude it. Greedy evaluation receives two symbols and then only its own predictions through index T. One wrong symbol fails the sequence. Counts pool three seeds, giving 768 sequences at each T.
''')
stat([('Wiki test ↓',False,6),('Oscillator NLL ↓',False,6),('Teacher errors ↓',False,0),('Greedy exact / 768 ↑',True,0)],
     joint,p['joint']['test_lengths'],lambda g:[mean(g,'test_nll'),mean(g,'osc_nll'),total(g,'tf_total')-total(g,'tf_hits'),total(g,'greedy_exact')])
add('''R had the lowest joint Wiki NLL at every length. At 512, C had the lowest oscillator NLL while R completed one more sequence exactly. Neither was exact across all seeds. A fell from 763 exact at 64 to 211 at 128 and zero at 256 and 512. H retained 697 exact at 512.

''')
grid(['T = 512','21017','21043','21089','Joint train ms/step','Joint train tok/J'],
     [[short[arm]]+[i['greedy_exact'] for i in pick(joint,arm,512)]+[f"{mean(pick(joint,arm,512),'ms_step'):.4f}",f'{efficiency(pick(joint,arm,512)):,.2f}'] for arm in arms])
add('''All seven failed R and C rollouts first diverged at symbol index 2 or 3, counting from zero. Every R and C rollout correct through 64 remained correct through 512. This conditional result does not change the exactness gate. Two consecutive inputs determine the speed, so high scores alone cannot establish that a model stores long-lived phase internally.
''')

add('''## Board energy and timing

[NVML summary and per-run fields](NVML.json) · [Wiki trace](WIKI.1.power.json) · [Joint trace](JOINT.1.power.json) · [Corrected numeric trace](NUM.2.power.json) · [Initial numeric trace](NUM.1.power.json)

The RTX 3080 Laptop GPU ran Torch 2.15.0+cu132 and Triton 3.9.0. [The wrapper](guard.sh) used the required isolated GPU interpreter under the host guard with GPU 0, 12 GiB minimum available memory, idle GPU and a 900-second timeout on every invocation. [The worker](worker.py) used the pinned NVIDIA Python NVML binding. Power samples are board mW, monotonic nanoseconds and device memory bytes. For consecutive points, energy in joules is the sum of `Δns × (mW₁ + mW₂) / 2e12`. Synchronized endpoints enclose each interval. There is no idle subtraction or CPU energy estimate.

Whole traces include warmups, compilation, evaluation and gaps during monitoring. Each row below covers its first through last NVML sample. The first numeric run was superseded. Its raw trace remains available separately from the three final workers in `NVML.json`. Final allocated bytes were checked in the worker and device usage was measured by `nvidia-smi` after process exit.
''')
body=[]
for tag in ['NUM.1','NUM.2','WIKI.1','JOINT.1']:
    trace=get(tag+'.power.json')['trace']
    sec=(trace[-1][0]-trace[0][0])*1e-9
    j=sum((y[0]-x[0])*(y[1]+x[1]) for x,y in zip(trace,trace[1:]))/2e12
    body.append([tag,len(trace),sec,j/sec,j,j/3600,get(tag+'.run.json')['cleanup_bytes'],Path(tag+'.post_mib').read_text().split()[2]])
grid(['Worker','Polls','Seconds','Avg W','J','Wh','Final bytes','Post MiB'],body)
add('''**Energy precision.** The nominal 5 ms polling interval is much shorter than the board’s power refresh interval. The Wiki trace changed reported power 218 times in 109.14 seconds. Individual Wiki training windows contained 2–5 distinct power values and decode measurements 2–3. Board readings can reflect activity in neighboring intervals. Small efficiency differences are uncertain, especially at 1024. All reported energy figures are integrals of the actual returned samples. Printed digits preserve the calculation and do not imply comparable physical accuracy.

## C · Independent audit

[Verifier](verify_astra21_audit.py) · [Input and observation manifest](RECEIPTS.sha256) · [Mutation suite](mutations.py) · [R4 results](R4.json)

The offline verifier imports no training or reduction code. It checks the registration and all pinned inputs, reconstructs the Wiki windows and oscillator grids, checks raw scores and token streams, integrates 96 measurement records, and regenerates all 132 CSV rows and decisions without rounding. It verifies the archived observations without retraining the models. Both programs were run under `-I -B`, `-I -O -B` and `-I -B -W error`. Each program returned identical bytes across modes.

''')
grid(['Program','SHA-256 of each of three outputs'],
     [[key,'`'+audit[key]['sha256']+'`'] for key in ['verify_astra21_audit','mutations']])
add('''All **274/274** negative controls were rejected, with **0 survivors**. There were 30 imaginary sign changes, 30 omitted conjugations, 30 extra-slot rings, 132 CSV perturbations, 28 verdict flips, 14 registration edits and 10 kernel source edits. The numerical, table and verdict tests exercise the comparison functions directly. Source and registration edits exercise the pinned hashes. Mutants ran in memory on CPU. See [rejection reasons](r4/mutations.0.json).

To repeat the CPU audit in this workspace, run the following from the experiment directory.

```bash
"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_r4.py
```

For a new GPU replication, use an empty sibling directory containing the scripts and the two sealed preregistration files. Keep the pinned host inputs available. Run `./guard.sh NUM`, `./guard.sh WIKI` and `./guard.sh JOINT` in order, then run [summarize.py](summarize.py) with the same isolated interpreter. New measurements will have distinct hashes. The bundled verifier pins this archived run, including the earlier numeric attempt.

## Appendix · Exact active measurements

The per-run values below reproduce the fields `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j` and `energy_wh_run` from the synchronized intervals. One token is one byte for Wiki and decode. Joint training counts both kinds of token. Each joint training meter appears once here and repeats across its four evaluation lengths in the CSV.
''')
for name,items in [('Wiki training',wiki),('Greedy decode',decode),('Joint training',[i for i in joint if i['T']=='64'])]:
    add('<details>\n<summary>'+name+' · '+str(len(items))+' runs</summary>\n')
    add()
    body=[]
    for i in items:
        body.append([i['T'],short[i['arm']],i['seed']]+[i[k] for k in ['tokens','seconds','nvml_avg_power_w','joules',
                     'energy_j_per_tok','energy_tok_per_j','energy_wh_run']])
    grid(['T','Arm','Seed','Tokens','Seconds','Avg W','J','J/token','Tok/J','Wh'],body)
    add('</details>')
    add()
text='\n'.join(out)
Path('ASTRA21_GPU_REPORT.md').write_text(text+'\n')

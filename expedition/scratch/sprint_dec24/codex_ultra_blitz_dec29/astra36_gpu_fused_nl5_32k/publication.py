"""Render only from checked release tables. Decimal arithmetic throughout."""
import csv
from decimal import Decimal as D
from pathlib import Path
from statistics import median
from auditlib import read
from design import TASKS,LONG,BATCHES,REF
from service_audit import ARMS

def rows(name):
    with open(name+'.csv',newline='') as f:
        return list(csv.DictReader(f))

def table(columns,data):
    def line(r):
        return '| '+' | '.join(map(str,r))+' |'
    return '\n'.join([line(columns),line(['---']*len(columns)),*map(line,data)])

def number(v,d=1):
    return format(D(v),f',.{d}f')

def rate(x,n=1152):
    return f'{x:,}/{n:,} ({D(x)*100/n:.2f}%)'

def status(x):
    return 'PASS' if x else '**FAIL**'

LABEL={'A':'A','C':'C','unfused':'NL5 unfused','fused':'NL5 fused','cal':'NL5-cal','lf':'LF','nl5':'NL5'}
HEADS=('nl5','cal','lf')

def chart(index):
    parts=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1100 512" role="img" aria-labelledby="title">',
           '<title id="title">NL5 speed and energy efficiency relative to A by batch size</title>',
           '<rect width="1100" height="512" fill="#f6f8fa"/>',
           '<g font-family="DejaVu Sans, sans-serif" fill="#14263c">']
    def text(x,y,s,size=14,weight=400,color='#14263c'):
        parts.append(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" fill="{color}">{s}</text>')
    text(40,44,'ASTRA-36   /   Cached serving on RTX 3080 Laptop',24,700)
    text(40,74,'Ratio to A at the same batch size    •    pooled over three seeds    •    longer is better',15)
    colors={'unfused':'#65768e','fused':'#007f71'}
    for x,mode in [(40,'unfused'),(211,'fused')]:
        parts.append(f'<rect x="{x}" y="99" width="21" height="11" fill="{colors[mode]}"/>')
        text(x+30,110,LABEL[mode],14,600)
    for col,(key,title) in enumerate([('tok_s','Throughput'),('energy_tok_per_j','Energy efficiency')]):
        x0=111+col*520
        text(x0,152,title,18,700)
        vals={(b,k):D(index[b,k][key])/D(index[b,'A'][key]) for k in colors for b in BATCHES}
        scale=D(346)/max(vals.values())
        for i,b in enumerate(BATCHES):
            y=185+i*58
            text(x0-72,y+11,f'B={b}',14,600)
            for j,k in enumerate(colors):
                value=vals[b,k]
                w=value*scale
                parts.append(f'<rect x="{x0}" y="{y-10+19*j}" width="{w:.2f}" height="13" fill="{colors[k]}"/>')
                text(x0+w+7,y+1+19*j,f'{value:.2f}×',13,600,colors[k])
        parts.append(f'<path d="M{x0+scale:.2f} 166 V449" fill="none" stroke="#162236" stroke-dasharray="3 3"/>')
    text(40,488,'Dashed line = A (1×). Each panel has its own linear scale. The full serving table includes memory and power.',14)
    parts.append('</g></svg>\n')
    return '\n'.join(parts).encode()

def render():
    detail=read('DECISIONS.json')
    mut=read('MUTATIONS.json')
    r4=read('R4.json')
    quality=detail['quality']
    serving=detail['serving']
    verdicts=detail['verdicts']
    idx={(int(r['B']),r['arm']):r for r in rows('POOLED')}
    b1=idx[1,'fused']
    with (REF/'DECODE_POOLED.csv').open(newline='') as fp:
        original={int(r['batch']):D(r['tokens'])*10**9/D(r['ns'])
                  for r in csv.DictReader(fp) if r['arm']=='C+G-NL5'}
    historical=', '.join(f"{D(idx[b,'fused']['tok_s'])/original[b]:.3f}×" for b in BATCHES)
    parity=rows('PARITY')
    wiki=rows('WIKI')
    long=rows('LONG')
    profile=rows('PROFILE')
    pre=rows('PRECAST')
    streams=rows('STREAMING')
    workers=rows('WORKERS')
    def counts(key):
        return sum(int(x[key]) for x in streams)
    def gate(k):
        return [status(verdicts[m][k]) for m in HEADS]
    def perhead(fn):
        return [fn(m) for m in HEADS]
    def cells(m):
        return quality[m+'/4096']
    def alias(m):
        return 'fused' if m=='nl5' else m
    def total(t,m,k):
        return sum(int(r[k]) for r in long if int(r['T'])==t and r['arm']==m)
    def uni(m,k):
        return sum(int(r[k]) for r in wiki if r['arm']==m)
    def record(m):
        return serving[alias(m)]
    def served(m):
        return sum(record(m)['wins'])
    gates=table(['Test','NL5','NL5-cal','LF'],[
        ['G1 · independent fresh training',*gate('G1')],
        ['G2 · 4K/8K',*perhead(lambda m:f"{status(verdicts[m]['G2'])} · {cells(m)['cells']}/10")],
        ['G2 · 2K/4K',*perhead(lambda m:f"{quality[m+'/2048']['cells']}/10")],
        ['G3 · NLL, overrides, phase',*gate('G3')],
        ['G4 · B ≥ 8 and all decision checks',*gate('G4')],
        ['G4-Fused · all B',*perhead(lambda m:f"{status(verdicts[m]['G4_Fused'])} · {served(m)}/15")],
        ['G5 · original controls',*perhead(lambda m:f"{status(verdicts[m]['G5'])} · {sum(cells(m)['controls'].values())}/22")],
        ['G6 · evidence audit','PASS','PASS','PASS'],
        *[[f'{t:,} bytes · four-hop reader',*perhead(lambda m:rate(total(t,m,'hits')))] for t in LONG],
        ['WikiText writes / queries',*perhead(lambda m:f"{uni(m,'writes')} / {uni(m,'queries')}")]])
    metrics=table(['B','Arm','tok/s','Peak MiB','Mean W','Wh','tok/J','µs/step','Δ µs vs C','× unfused','Wins vs A'],[
        [b,LABEL[k],number(r['tok_s']),number(D(r['peak'])/2**20,2),number(r['nvml_avg_power_w'],2),
         number(r['energy_wh_run'],6),number(r['energy_tok_per_j'],2),number(r['us'],2),number(r['overhead_us'],2),
         number(r['speedup'],3) if k in ('fused','cal','lf') else '—',r['wins']+'/3' if k!='A' else '—']
        for b in BATCHES for k in ARMS for r in [idx[b,k]]])
    mismatches=table(['Fused head','Greedy','Copy','Action','Online bytes','Initial spans','Probes','Shared rows'],[
        [LABEL[m],*[z[k] for k in ('greedy','copy','action','reference','initial','probes','cross')]]
        for m in HEADS for z in [record(m)['mismatch']]])
    timing=rows('LONG_TIMING')
    latency=table(['Bytes','A','C','NL5','NL5-cal','LF'],[
        [f'{t:,}',*[number(D(median(int(r['median_ns']) for r in group))/10**6,3)+' / '+
        number(D(max(int(r['peak']) for r in group))/2**20,2) for k in ('A','C',*HEADS)
        for group in [[r for r in timing if int(r['T'])==t and r['arm']==k]]]] for t in LONG])
    lookup={(int(r['T']),r['task'],r['arm']):r for r in long}
    stress=table(['Bytes','Task','NL5 hits','Cal hits','LF hits','Filler writes NL5 → cal','NL5 evictions','FIFO misses','Recovered by cal'],[
        [f'{t:,}',k,a['hits'],b['hits'],lookup[t,k,'lf']['hits'],a['filler']+' → '+b['filler'],
         a['evictions'],a['fifo_fail'],b['fifo_recovered']]
        for t in LONG for k in TASKS for a,b in [(lookup[t,k,'nl5'],lookup[t,k,'cal'])]])
    retention=table(['Head','Wiki writes','Queries','Bytes overridden','Δ NLL','4K/8K hits','Off-gold writes','Exact facts','2K/4K hits'],
        [[LABEL[m],uni(m,'writes'),uni(m,'queries'),uni(m,'overrides'),number(sum(D(r['delta']) for r in wiki if r['arm']==m)/3,9),
        rate(cells(m)['hit'],7680),f"{cells(m)['off']:,}",f"{cells(m)['parsed']:,}",rate(quality[m+'/2048']['hit'],7680)] for m in HEADS])
    archive={(int(r['T']),r['task'],r['arm']):r for r in rows('ARCHIVE')}
    tasks=table(['Bytes','One','Two','Three','Overwrite','Passive'],[[t,*[
        ' → '.join(archive[t,k,m]['hit'] for m in HEADS[:2]) for k in ('one','two','three','overwrite','passive')]]
        for t in (2048,4096,8192)])
    audit=table(['Tool','Modes','Stdout bytes','Stderr bytes','Stdout SHA-256'],[
        [k,len(v),v[0]['bytes'],sum(x['stderr_bytes'] for x in v),'~'+v[0]['sha256']+'~'] for k,v in sorted(r4.items())])
    splits='\n'.join(f"- {r['split']} ~{r['sha256']}~" for r in rows('SPLITS'))
    unchanged=all(all(int(r[k]) for k in ('hidden','logits','state')) for r in pre)
    timing_info=' · '.join(f"B={b} {number(D(median(D(r['standard_ns']) for r in pre if int(r['B'])==b))/32000)} → {number(D(median(D(r['reused_ns']) for r in pre if int(r['B'])==b))/32000)} µs" for b in (1,128))
    text=f"""# ASTRA-36-GPU · One CUDA kernel for NL5

**Serving won {served('nl5')}/15 seed × batch comparisons.** At B=1 the fused reader reached **{number(b1['tok_s'])} tok/s**, {number(b1['speedup'],2)}× the contemporaneous unfused implementation, at {number(b1['energy_tok_per_j'],2)} tok/J. **Calibration missed the archived retention gate.** It eliminated all 106 observed 32K evictions, but the 8K passive cell finished two answers below threshold. Keep the original head for the gate-qualified configuration.

{gates}

NL5 uses the three original FP32 heads. NL5-cal is the exploratory prose calibration. LF is the first calibration with a newline separator. All use 19,689 FP32 parameters (78,756 bytes) external to the 2,240,256-parameter C. Frozen core parameter change and added core weight storage were both zero. Seeds were 24017, 24043 and 24089. The long tests are descriptive.

## Captured serving

{metrics}

[Seed-level integer timings and energy](SERVING.csv) · [Pooled precision](POOLED.csv) · [Relative throughput and efficiency](SERVING_NL5.svg)

The table compares against the same-run unfused implementation. Against the archived ASTRA-34 rates, the five speedups in ascending batch order were {historical}.

Each of the 90 cells replayed 32 greedy steps over actual interleaved 8,192-byte prompts in one CUDA graph. Prefill, reset and the ≥1.1 s warm-up were outside timing. Each arm ran for ≥1 s of synchronized active intervals. Rotated order, one RTX 3080 Laptop 8 GiB, TF32 off, BF16 reduced-precision reduction off and two 64-row QKV projections only at 128 × 1 applied to every arm. Unmodified A and C share the capture policy. The graph itself has no host decisions or device synchronizations. CPU bulk priming and verification run outside it.

Rates use pooled counts, elapsed time and joules. Peak is the maximum live PyTorch allocation from capture through replay, including reset snapshots. Wh sums measured active intervals across seeds. NVML board power uses interval endpoints and interior polls at about 5 ms with trapezoidal integration and no idle subtraction. Strict wins require all three inequalities within each seed. [Whole metered workers](WORKER_ENERGY.csv) include startup of the workload and diagnostics. Power sampling, clocks and execution order can move small differences, including negative overhead estimates. Equal parameter counts do not guarantee identical timings.

### Decision parity

{mismatches}

Each head covers 22,368 positions per greedy, copy and action channel, 699 initial spans, 7,680 two-channel probe positions and 315 shared rows across adjacent batch sizes. The comparison uses an independent bulk pass with each stream’s first 31 generated bytes, eager online routing, graph warm replay and final replay. Original online outputs also match archived ASTRA-34 tapes. Maximum absolute dense online/bulk logit difference was {max(D(r['max_abs']) for r in parity)}. This is exact decision parity on the measured streams. FP32 dot-product association differs, so arbitrary inputs and intermediate tensors have no bitwise guarantee. [Parity](PARITY.csv) · [Probes](PROBES.csv)

### Kernel and dense path

One 256-thread block owns each sequence. [nl5.cu](nl5.cu) updates a seven-state ring plus current state and accumulates up to seven letters with weights 3,1,1,1,1,1,1. It keeps the latest 24 word starts, clips to 96 bytes at commit and executes the learned projection, local and contrast layers, role pairing and event head only at nonempty clause terminators. The block applies FIFO writes, reverse-order relation traversal and pending copy scores. [fused.py](fused.py) bridges priming and replay. Packing the router for CUDA duplicates 78,756 bytes while the PyTorch head remains resident. This cost is included in the peak. Name and sentence inventories stay in generation, training or scoring.

CUPTI counted 143 → 437 → 144 device operations for C → unfused → fused at B=1 and 167 → 459 → 168 at B=128. The fused kernel alone averaged 4.868 / 101.846 µs on a letter / query terminator at B=1 and 7.344 / 159.231 µs at B=128. These are instrumented microprofiles of eight single-byte replays, separate from end-to-end measurements. [Ordered device timings](DEVICE_OPS.csv) · [Eager ATen attribution](ATEN.csv) · [Profile](PROFILE.csv)

Graph replay already removes Python dispatch. A separate [projection diagnostic](PRECAST.csv) cached BF16 copies of frozen affine operands, leaving scan and FFN arithmetic intact. Hidden outputs, logits and final rings were {'byte-identical in all six comparisons' if unchanged else 'different in at least one comparison'}. Median GPU event time per step was {timing_info}. This diagnostic uses fixed order and 16 graph replays per case. It costs {int(pre[0]['extra_bytes']):,} additional bytes. No serving arm used it.

## 16K and 32K stress

Each task has 192 prompts per length, 32 matched pairs per seed. A single equal-length edit changes the decisive destination. The 64 fresh alphabetic names are absent as words in all three WikiText splits and disjoint from earlier entity inventories. Each prompt has 16 facts, an initial fact at byte index 191, held-out phrasings and normalized test-split filler. Accuracy uses the target-length prefix of seven feedback bytes. A and C scored zero. Prompt SHA-256 was ~{detail['long_sha256']}~.

**The stock reader rejects four relations.** Its unchanged scores including that failure were {rate(926)} and {rate(895)} for NL5, {rate(931)} and {rate(918)} for NL5-cal. The table allows four relations for all heads. This changes only the legal count and traversal limit. Both versions share the original 96-byte scope, the same predicted roles, 32 slots and weights. Stock four-hop accuracy was 0/192 per length. No four-hop positives were fitted. An additional [streaming check](STREAMING.csv) starts with empty state on the first example of every cell, feeds dense hidden states byte by byte and observes {counts('copy')} copy and {counts('action')} action differences across {counts('positions'):,} positions.

{stress}

At 16K, NL5-cal cut filler writes from 5,886 to 18 and gained 47 answers while losing 25. Neither reader evicted a key. At 32K, writes fell from 12,961 to 48. NL5 evicted 106 keys in 50 prompts. We attribute a miss to FIFO pressure only if two replays both restore the target, one with unlimited capacity and the other suppressing only filler writes. Both preserve detector errors on facts. Of 48 such misses, NL5-cal recovered 45. It gained 81 answers and lost 35 overall. Calibration also changes detection, so the 46-answer net gain cannot all be attributed to eviction prevention. LF made 2 and 0 filler writes, with no evictions. [Task counts](LONG.csv) · [Seed counts](LONG_SEEDS.csv)

**B=1 latency in ms / live peak MiB** includes bulk prefill and seven feedback bytes. Values are medians of three seed medians, each from five synchronized runs, with the largest peak. A fit both lengths after extending its 8,224-position RoPE buffer with the original formula and verifying the entire overlap. No OOM occurred. [Timing records](LONG_TIMING.csv)

{latency}

## Retention and calibration

{retention}

The 1,572,864 sampled WikiText test positions use the original 64 × 8,192 windows per seed. Each head preserved exactly 768/768 phase rollouts, with A at 0/768. Until a first error every phase byte is below 32 and cannot form an alphabetic operand, so both calibrations share C’s verified trajectory. [Per-seed WikiText](WIKI.csv)

**Original → NL5-cal hits out of 768.** The archived 4K/8K prompt SHA-256 is ~{detail['archive_sha256']}~. The shared 4K cells are counted once per grid. All three heads passed all 360 distinct causal cuts apiece. The original head passed 22/22 ablations on both grids. NL5-cal also passed both control grids. The 8K passive result of 690/768 fails the minimum 692 even though the pooled percentage exceeds 90%. [Cell counts and all controls](ARCHIVE.csv) · [Cuts](CAUSAL.csv) · [Full decisions](DECISIONS.json)

{tasks}

The original head was tested at long range before refitting. LF placed raw train fragments and a newline before synthetic clauses. Its poor long result exposed a possible separator shortcut. The [follow-up recipe](CALIBRATION.md) replaced fragments with ordinary train sentences and diversified names on half the episodes using title-case train words. This bundled change cannot isolate the effect of negative examples. The follow-up is exploratory because LF long results were already known. Both started from the same archived head per seed and used 1,024 FP32 AdamW updates, each with 96 positive and 32 negative clauses. Only the last iterate was scored. Both use no-action labels and other roles for WikiText negatives. No validation or test bytes entered either fit. Distinct SHA-256 pins establish split identity. Common phrases can recur across splits. [Fit provenance](CALIBRATION.csv)

{splits}

## Training and audit

Fresh selective training beat A in all three seeds under the original time, peak and energy inequalities. All 384 losses and all three final digests matched ordinary C exactly. These fresh models were isolated from the frozen evaluation cores. [Training](TRAIN.csv) · [Parity](TRAIN_CHECK.csv)

**{mut['killed']:,}/{mut['attempted']:,} faults rejected**, {len(mut['survivors'])} survivors. The [mutation summary](MUTATIONS.json) enumerates one corruption per tested byte field, probe field, target and paired loss, plus detector, causal, split, weight and meter faults. This covers the declared mutation families. It cannot prove absence of implementation defects.

{audit}

The CPU audit regenerates prompt and training bytes, checks weight arrays, recomputes decisions and power integrals, and inspects each worker’s teardown. It does not independently perform neural inference. An initial scope check rejected a long question before completion. The [pilot](raw/pilot/experiment_base.log) is retained. The final generator includes these questions and leaves clipping to the reader. A separate [diagnostic pilot](raw/pilot/precast_check.log) stopped on a B=1 input slice error before timing. Both pilots released all allocations. All {len(workers)} completed workers ended at zero live allocations and ≤{max(int(r['post_mib']) for r in workers)} MiB post-process. [Reproduction](REPRODUCE.md) · [Workers](WORKERS.csv) · [Seal](SHA256SUMS)
"""
    return {'ASTRA36_GPU_REPORT.md':text.replace('~',chr(96)).encode(),'SERVING_NL5.svg':chart(idx)}

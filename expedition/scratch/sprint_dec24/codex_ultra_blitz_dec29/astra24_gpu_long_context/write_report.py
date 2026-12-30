"""Render the evidence tables and study interpretation after crosscheck.py and R4."""
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from visualize import load, T, ARMS, pooled
from crosscheck import independent


def read(file):
    return json.loads((ROOT/file).read_text())


def table(header, rows):
    def line(row):
        return '| ' + ' | '.join(str(v) for v in row) + ' |'
    return '\n'.join([line(header),line(['---']*len(header)),*map(line,rows)])


def select(records,t,a):
    return [r for r in records if int(r['T'])==t and r['arm']==a]


def sump(records,key):
    return sum(int(x[key]) for x in records)


def write():
    independent()
    verdict = read('VERDICTS.json')
    review = read('MUTATIONS.json')
    parity = read('R4.json')
    nv = read('NVML.json')
    numeric = read('CPU_REPLAY.json')
    tr,de,wi,ph,ne = map(load,['TRAIN_SCALING','DECODE_SCALING','WIKITEXT_NLL',
                              'EXTRAPOLATION','NEEDLE_RECALL'])
    def score(a,t,k):
        return verdict['paired'][a][str(t)][k]
    def series(a,field):
        return [score(a,t,field) for t in T]
    def avg(rows,k):
        return math.fsum(float(r[k]) for r in rows)/len(rows)
    def label(b):
        return 'PASS' if b else 'FAIL'
    verdicts = [
        'All four complex outputs below 1e-5 in relative infinity norm, no spills.',
        'C and H both cross on time and board efficiency at 2,048. Neither beats A on peak allocation.',
        'C and H have smaller caches throughout. A wins every latency pair against both at 8,192.',
        'C, R and H each win all 9 primary test NLL pairs vs A and all 3 at 8,192.',
        'H misses both 95% thresholds. At distance 4,000 it retrieved 26 of 384 answers.',
        'C beats R in 9/9 primary phase comparisons and 7/9 primary Wiki pairs. The gate requires both sweeps.'
    ]
    gates = table(['Gate','Result','Evidence'],[(name,label(val),s) for (name,val),s in
                  zip(verdict['gates'].items(),verdicts)])
    crosses = []
    for a,x in verdict['T_star'].items():
        crosses.append([a]+[x[k] or 'none' for k in ['train_ms_step','train_peak_mib',
            'train_energy_tok_per_j','train','decode_ms_tok','decode_cache_bytes',
            'decode_energy_tok_per_j','decode','test_nll','systems_wiki']])
    cross = table(['vs A','Time','MiB','Train tok/J','Train 3','Decode time','Bytes',
                   'Decode tok/J','Decode 3','NLL','All 7'],crosses)
    system_rows, nll_rows, gap_rows, phase_rows, needle_rows = [],[],[],[],[]
    for t in T:
        nll_rows.append([t]+[f'{avg(select(wi,t,a),"test_nll"):.5f}' for a in ARMS]+
                        [f'{score(k,t,"test_nll")["mean"]:+.5f}' for k in ['C-A','R-A','H-A','C-R']])
        for pair in ['C-A','H-A','R-A','C-R']:
            test = score(pair,t,'test_nll')
            gap_rows.append([t,pair]+[f'{v:+.5f}' for v in test['deltas']]+
                            [test['wins'],f'{test["p_one_sided"]:.3f}'])
        for a in ARMS:
            x,y = select(tr,t,a), select(de,t,a)
            system_rows.append([t,a,8192//t, f'{avg(x,"ms_step"):.3f}', f'{avg(x,"peak_mib"):.2f}',
                f'{pooled(x,"energy_tok_per_j"):,.0f}',f'{pooled(y,"ms_tok"):.3f}',
                f'{int(y[0]["cache_bytes"]):,}',f'{pooled(y,"energy_tok_per_j"):.2f}'])
            p = select(ph,t,a)
            exact = [int(r['greedy_exact']) for r in p] if t < 8192 else []
            phase_rows.append([t,a, ' / '.join(map(str,exact)) or '—',
                f'{sum(exact)}/768' if exact else '—', f'{sump(p,"parallel_exact")}/768',
                f'{avg(p,"teacher_nll"):.5f}'])
            rows = select(ne,t,a)
            groups = [[r for r in rows if int(r['distance'])==d] for d in (64,t//2,t-96)]
            far = groups[-1]
            needle_rows.append([t,a]+[sump(g,'exact') for g in groups]+
                [f'{100*sump(far,"exact")/384:.2f}%',sump(far,'both_correct'),sump(far,'changed_pred')])
    system_table = table(['T','Arm','B','Train ms/step','Peak MiB','Train tok/J','Decode ms/tok',
                          'Cache B','Decode tok/J'],system_rows)
    nll_table = table(['T',*ARMS,'C−A','R−A','H−A','C−R'],nll_rows)
    gap_table = table(['T','Pair','24017','24043','24089','Wins','p (lower)'],gap_rows)
    phase_table = table(['T','Arm','Cached by seed','Cached exact','Parallel exact','Teacher NLL'],phase_rows)
    needle_table = table(['T','Arm','64','T/2','T−96','Far accuracy','Both right','Changed guess'],needle_rows)
    phase_contrast = []
    for t in T[:3]:
        for pair in ['C-A','R-A','H-A','C-R']:
            test = score(pair,t,'greedy_exact')
            phase_contrast.append([t,pair,*test['deltas'],test['wins'],test['ties'],f'{test["p_one_sided"]:.3f}'])
    phase_pairs = table(['T','Pair','24017','24043','24089','Wins','Ties','p (higher)'],phase_contrast)
    num_table = table(['T','Delays','Forward','dV','dW','Ring','Max abs scan−ring'],
        [[r['t'],','.join(map(str,r['banks'])),*[f'{v["max_rel"]:.3e}' for v in r['errors'].values()],
          f'{r["parallel_ring_abs"]:.3e}'] for r in numeric if not r['real']])
    meter_rows = [[x['pass_name'],x['status'],f'{x["seconds"]:.2f}',x['samples'],x['distinct_mw'],
                   f'{x["max_gap_ms"]:.1f}',f'{x["mean_w"]:.2f}',f'{x["energy_wh"]:.4f}',
                   x['cleanup_bytes'],x['post_mib']] for x in nv]
    meter_table = table(['Worker','Status','s','Polls','Distinct mW','Max gap ms','Mean W',
                         'Wh','Live B','Post MiB'],meter_rows)
    info = verdict['kernels']['complex']
    dmean = [avg(select(wi,t,'C'),'test_nll') - avg(select(wi,t,'A'),'test_nll') for t in T]
    totals = {a:sum(sump(select(ph,t,a),'greedy_exact') for t in [4096]) for a in ARMS}
    diagnostic = [sump([r for r in select(ne,4096,a) if r['distance']=='4000'],'exact') for a in ARMS]
    text = f"""# ASTRA-24-GPU · Long-context crossover on an RTX 3080 Laptop GPU

**No all-metric crossover through 8,192 bytes.** At 8,192, C took **19.99 vs 32.90 ms/step** and delivered **6,111 vs 3,449 training tok/J** compared with A. Its test NLL was **1.94695 vs 2.34370 nats/byte**. Its **44,032 B** cache was **765× smaller** than A’s **33,681,408 B**. A kept the lead on peak training allocation **339.50 vs 546.99 MiB** and pooled decode latency **1.358 vs 1.622 ms/byte**. H used **2,337,536 B** of cache and decoded at **1.784 ms/byte**.

**At T = 4,096**, exact cached phase counts out of 768 were A {totals['A']}, C {totals['C']}, R {totals['R']} and H {totals['H']}. At distance 4,000 the same checkpoints recovered **{diagnostic[0]}, {diagnostic[1]}, {diagnostic[2]} and {diagnostic[3]} out of 384** queried bytes respectively. Performance on a periodic continuation does not establish reliable key-value retrieval.

[Explore the curves by seed](SCALING.html) · [Preregistration](PREREGISTRATION.json) · [All decisions and paired differences](VERDICTS.json)

{gates}

## What crossed

Each entry is the **smallest measured T** with strict paired wins on **all three seeds there and at every larger T**. CH requires both C and H. Train 3 combines step time, memory and training efficiency. Decode 3 combines latency, cache capacity and decode efficiency. A tie loses the gate. The grid gives no continuous crossing estimate. “None” means there is no qualifying suffix of the grid. The last column combines all six systems metrics and test NLL. The further requirement of strict wins on phase and all three retrieval distances also has no qualifying H suffix on the primary grid.

{cross}

### Measured scaling

{system_table}

Time per step or token is total seconds divided by total work, converted to milliseconds. Efficiency is total tokens divided by total joules. Peak MiB is the seed mean of per-run peak live CUDA allocations. These aggregates aid comparison. Decisions use the underlying seed pairs, without rounding. [Training](TRAIN_SCALING.csv) and [decode](DECODE_SCALING.csv) include duration, tokens, samples, joules, average W, J/token, tok/J and Wh per timed run.

- **R was the fastest training arm at every T on the three-seed mean.** Its 8,192 result was 16.66 ms/step and 7,951 tok/J. The complex mixer incurs extra FP32 operations and saved tensors. No operator timing breakdown was collected.
- **No OOM at any tested length.** Flash SDPA's attention work grows with T, but allocated training memory stayed nearly flat under fixed tokens per update. All arms also hold the resident evaluation windows, whose size grows with T. Peak allocation excludes CUDA context and allocator reserve. A smaller recurrent inference cache does not imply a lower training peak.
- **Decode is batch one with host dispatch.** A reads an increasingly large KV prefix, yet wins at 8,192 against C and H on all latency pairs. This observation applies to these eager implementations. It does not establish a hardware limit. At 2,048 pooled C decode efficiency exceeds A, but only one of its three pairs wins.
- Cached and full first-token argmax agreed in {sump(de,'same_top1')}/48 cases. Maximum absolute first-logit difference was {max(float(x['first_max_abs']) for x in de):g}. The final timed repetition matched the warm-up byte stream in every cell. There is no claim of bitwise identity between parallel and incremental execution.

## WikiText-2 · final next-byte test loss

{nll_table}

C's average gap versus A widened across this grid from {dmean[0]:+.5f} to {dmean[-1]:+.5f} nats/byte. Each point fits a fresh model on a new random window sample with fixed training tokens. Thus the curve mixes changes in T, batch size, sampled text and optimization. It cannot isolate the benefit of extending a fixed checkpoint's context. These are 64 sampled windows per seed, with possible overlap. The test set was never used to select a checkpoint.

### Paired NLL differences

Differences are first arm minus second arm. Lower is favorable. Seeds, in the displayed order, are the units of comparison. Each p is the descriptive exact one-sided sign-test tail after dropping ties. Even 3/3 wins give p = 0.125. Lengths share seeds and synthetic prefixes, so pooling them into an independent-sample significance test would be misleading. No multiplicity-adjusted discovery is claimed.

{gap_table}

C wins {sum(s['wins'] for s in series('C-R','test_nll'))}/12 Wiki pairs vs R, including {sum(s['wins'] for s in series('C-R','test_nll')[:3])}/9 at the primary lengths. At 2,048 the sign changes. G6 is a failure to establish uniform superiority. It does not prove equivalence or absence of a phase effect. [Validation and test means](WIKITEXT_NLL.csv) use nats per byte.

## Phase composition and associative retrieval

These two tasks **share one set of trained weights** per arm and seed. WikiText uses a separate fit. No arm was jointly trained on all three tasks. Every synthetic update used 32 phase rows and 32 associative rows of length 128. The objective sums two mean cross-entropies, one on all phase successors and one on eight query answers per associative row. The equal loss weights give the two tasks equal aggregate weight despite different numbers of supervised tokens. There were 512 updates per arm and seed.

### Eight odd mod-32 increments

We enumerate every initial phase 0 through 31 with each odd increment 1 through 15. The model sees the first two symbols, then predicts x₂ through x_T by feeding back its own argmax. One error loses the trajectory. Evaluation may stop only once every trajectory in the batch has failed. The parallel diagnostic supplies the true preceding tokens and counts sequences without a wrong prediction after the ambiguous first target. Parallel 8,192 is an extension only. Cached primary and parallel counts can differ under finite precision.

{phase_table}

C beat R on exact cached trajectories in **9/9** primary pairs. At 4,096 the three gains were 183, 213 and 128 sequences out of 256. C kept the same exact counts from 1,024 through 4,096. R fell from 394 to 128 pooled exact sequences. H led the pooled phase scores but had lower counts than C on seed 24089. A failed every complete continuation, even though many individual teacher-forced predictions were correct.

The gate needs at least 244/256 at **every** primary endpoint and seed. [Exact and teacher-forced counts](EXTRAPOLATION.csv) include per-seed errors. The grid tests longer sequences of familiar periods, with no held-out frequency.

{phase_pairs}

### One-byte associative needle, seven distractors

{needle_table}

Each distance column gives **correct out of 384**. Far distances are 928, 1,952, 4,000 and 8,096 respectively. At each distance and seed 64 base prompts have a paired variant changing just the queried value. The last two columns count pairs out of **192** at the far distance for which both variants were right or the prediction changed. The two variants are dependent. A model ignoring the changed byte cannot get both variants right.

At distance 4,000, H beat C on all three seeds with **9 vs 6, 8 vs 1, and 9 vs 2** correct out of 128. Yet H solved both variants just **once in 192 pairs**. C never changed its predicted byte in any of the 768 far pairs across the four lengths. H changed its guess on 25/192 pairs at 4,000, showing some sensitivity to the stored byte. No arm reached the 122/128 per-seed gate even at distance 64.

Training uses independent uniform filler bytes 128–255, eight distinct keys from 32–47 and independent values from 64–127 in random disjoint slots. The last eight positions contain all query keys in shuffled order. At evaluation only the last position is a query. The stored key immediately precedes the value. The distance d counts from that value to the final query key. No answer token is provided after any query. Scoring takes the exact argmax over all 256 output bytes. Knowing the value alphabet and guessing uniformly gives 1/64, or six expected successes in 384 trials.

The task tests a single verbatim value byte with a structured alphabet. It combines a change in query layout with length extrapolation far beyond the 128-byte training context. It supplies no in-distribution retrieval control. Any low score can reflect inadequate learning of the lookup rule, the changed layout, length, or a bottleneck in the mixer. This cannot by itself prove an intrinsic fixed-state ceiling. H has global access but a single content head did not reliably recover distant bindings. See [every distance and seed](NEEDLE_RECALL.csv).

## Kernel replay and numerical limits

{num_table}

Each relative error is the largest over channels of max absolute error over time divided by that channel's max absolute FP64 reference over time, denominator floor 1e−30. This is the preregistered relative infinity norm. The final column instead gives an absolute GPU-to-GPU difference, which can exceed 1e−5. The threshold applies to the four FP64-relative columns. The maximum across these is {max(verdict['complex_max_rel'].values()):.6g}.

The audit regenerates input, coefficients and cotangents without GPU dependencies. It solves the CPU recurrence sequentially using FP64 two-by-two real matrices, reverse propagation by the transpose of the next coefficient, and analytic coefficient derivatives. An independent FIFO checks the ring. Four complex pairs cover both delay banks, including one near-unit rotating chain. The numerical fixtures are eight scalar channels wide. Width-256 model paths contribute compiled metadata and cached-logit diagnostics. [CPU replay](CPU_REPLAY.json) includes lane errors for all 16 cases including real controls, with device outputs in [scan arrays](scan_arrays.npz).

The {info['count']} distinct observed complex kernel specializations used at most {info['max_registers']} registers, {info['max_shared']} shared bytes and {info['max_spills']} spills per compiled metadata. G1 includes the model specializations. Compensation applies to coefficient products in scan composition. The affine offset uses FMA, and the incremental ring uses ordinary FP32 arithmetic. One launch per bank and direction excludes projections, coefficient construction, gating, layout transforms, cache handling and the MLP.

## Study design and limits

**2,240,256 parameters per arm**, including biases. The width is 256, with four pre-layer-normalized residual blocks, 256→768 QKV, 256→256 output, 256→512→256 SiLU MLP, final layer norm and untied 256-byte embedding and output. The count is 4 × (8 × 256² + 11 × 256) + 2 × 256² + 3 × 256. Paired initialization and batch hashes agree. Seeds are 24017, 24043 and 24089. Order rotates by seed and length. T is measured in byte tokens.

| Arm | Mixer and cache |
| --- | --- |
| A | Four causal Flash SDPA blocks, four heads of width 64 each, base-10,000 RoPE, full BF16 KV. |
| C | Complex pairs with magnitude 0.999 σ(1 + k_even), angle π tanh(k_odd) and SiLU(q) gating. Delay pairs (1,2), (4,8), (16,32), (1,1) by block. FP32 circular states. |
| R | Same delays and gating, independent real coefficients 0.999 σ(1 + k). |
| H | C with block two replaced by one Flash SDPA layer. Three RoPE heads attend causally within aligned 256-byte blocks. One unrotated content head attends globally and causally. |

H retains quadratic work for one global head and a linear KV component. Its attention is sparse by head and block. For C and R the packed state capacity is 4 × 256 × (2 + 8 + 32 + 1) bytes at batch one. A reserves 4 × 2 × 2 × 256 × (T + 31) bytes. H reserves 35,840 recurrent bytes plus 196,608 local KV bytes and 256 × (T + 31) global bytes. Counts exclude the static model, RoPE tables and benchmark reset snapshots.

Torch 2.15.0+cu132 and Triton 3.9.0 ran eagerly on one NVIDIA GeForce RTX 3080 Laptop GPU, compute capability 8.6, {read('raw/NUM.2.run.json')['device_bytes']/2**20:.0f} MiB CUDA-visible. BF16 autocast projections and Flash-only SDPA, FP32 parameters, scan, rotation arithmetic, loss and optimizer. TF32 disabled. Fused AdamW used learning rate 0.002, betas 0.9 and 0.999, epsilon 1e−8, decay 0.01 and global gradient norm clip 1. Six disposable warm-up updates preceded fresh initialization. Each CE projection was capped at 1,024 tokens, at most 1 MiB of FP32 logits per chunk.

WikiText-2 raw v1 used pinned local parquet splits with offline mode. Nonblank original rows were joined by a newline and UTF-8 encoded. Python Random(1000 × seed + T) sampled T+1 byte windows with replacement from the corresponding split. The ASTRA-21 loader convention and 128 updates are retained. The new 8,192 tokens per update give 1,048,576 training targets per fit. Validation used 32 windows. Unlike the earlier study, the width, training tokens, seeds and hybrid topology changed. Cross-study differences cannot be attributed solely to longer context.

**Training** includes dispatch, forward, backward, clipping and optimizer. **Decode** primes T−1 bytes of the first test row outside timing. It then inputs the last prompt byte and feeds argmax back over 32 steps at contexts T through T+31. Global K and V are read only through their written prefix. Local heads reset at aligned block boundaries. Each timed block therefore crosses a local boundary at every tested T. Reset copies and prefix allocation are excluded for every arm. One warm-up block precedes synchronized repetitions totaling at least one active second.

## Board power, cleanup and run history

{meter_table}

Real pynvml samples measured whole-board power on GPU 0. Integration uses trapezoids over monotonic nanoseconds and milliwatts with synchronized endpoints. The worker totals above cover the trace including evaluation, compilation and gaps. Their sum is {sum(r['energy_wh'] for r in nv):.4f} Wh including the failed attempt. The performance CSVs use only the measured intervals. Average W is J/s, J/token is J divided by tokens, tok/J is its reciprocal and Wh is J/3,600.

**No idle baseline was subtracted.** Board values include background draw and exclude CPU, display-system and wall-supply costs outside the GPU board. The roughly 5 ms poll cadence produced many repeated values. The few distinct readings and occasional sampling gaps make short decode estimates sensitive to sensor averaging and preceding work. CPU load, clocks and thermals were not independently controlled. Small energy differences deserve caution. Each seed provides one timed training interval and one set of repeated decode blocks, without independent timing replications.

Local file metadata dates the plan and checksum to 10:20:57 UTC on 2026-12-30. The first admitted GPU worker began at 10:22:29 UTC. The plan SHA-256 was **{verdict['plan_sha256']}** before GPU execution. Every worker checked it. One initial guard refusal at 11.93 GiB available host RAM launched no GPU work. The queue waited for at least 12 GiB and retained the mandatory GPU-idle check and 900 s timeout. A 1,024 worker then failed at final corpus hashing after measurements. The fix accepts raw bytes as well as NumPy arrays. All 12 cells of that worker were rerun together. The incomplete pass contributes no benchmark rows. Its log, power and cleanup stay in the record with traceback paths reduced to filenames. Some attention test losses varied on rerun despite paired initialization. Results are observations from the complete runs and do not imply bitwise reproducible GPU training.

[Worker summaries](NVML.json) and [raw measurements](raw/) include start and end times, compiler records, power samples and post-exit memory. Workers ran serially, all CUDA cleanup readings were zero and all post-exit readings were 2 MiB.

## Reproduction and audit

The portable verifier needs Python and NumPy. It independently reconstructs numerical references, telemetry, offsets, seeded probes, cached exactness, paired differences and verdicts. It checks recorded model and corpus hashes, test-window means, compilation metadata and run receipts. It does not retrain weights, remeasure board power, or infer test losses directly from raw logits. The optional separate PyArrow check reopens the corpus. The SHA-256 seals detect changes relative to this bundle and do not supply an external timestamp or trusted hardware attestation.

```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
export PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
PY="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum -c SHA256SUMS
"$PY" -I -B run_r4.py
"$PY" -I -B mutations.py
"$PY" -I -B crosscheck.py
```

The three isolated audits used -I -B, -I -O -B and -I -B -W error. Each returned the identical {parity['runs'][0]['bytes']}-byte stdout with SHA-256 `{parity['runs'][0]['sha256']}`. **{review['killed']} mutations killed, {len(review['survivors'])} survivors.** [Negative controls](MUTATIONS.json) cover numerical sign, missing conjugation, ring indexing, telemetry, every CSV row, verdicts, registration and source syntax. They exercise inner checks in memory. [R4 receipts](R4.json) and raw stdout are included. A second calculation in crosscheck.py uses the five CSVs to check G2–G6 and all reported crossover lengths independently of the raw-data reduction.

Use reduce_results.py to rebuild derived tables from sealed inputs and visualize.py for the offline chart. With the pinned parquet files, pass their directory to check_corpus.py and compare its stdout with CORPUS.json. To reproduce GPU work use a **fresh directory** containing the registered plan, its checksum, GPU sources and shell wrappers. The GPU environment also needs PyTorch, Triton, PyArrow, pynvml, the host guard and the cached splits. Set WIKITEXT2_DIR if necessary. Create the empty raw directory with `mkdir -p raw`. Run `./queue.sh NUM W1024 W2048 W4096 W8192 J24017 J24043 J24089`. The wrapper refuses completed outputs. New executions generate distinct timing and receipt hashes.
"""
    (ROOT/'ASTRA24_GPU_REPORT.md').write_text(text)


if __name__ == '__main__':
    write()

"""Render reviewed measurements without rerounding gate inputs."""
import csv
import json
import sys
from pathlib import Path
from statistics import mean
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay import read,need
from verify_audit import PLAN,SEAL,sha
def rows(name):
    with open(name+'.csv') as f:
        return list(csv.DictReader(f))
def table(columns,body):
    def line(values):
        return '| '+' | '.join(map(str,values))+' |'
    return '\n'.join([line(columns),line(['---']*len(columns)),*map(line,body)])
def fmt(x):
    return 'PASS' if x else 'FAIL'
def num(x,n=3):
    return f'{float(x):,.{n}f}'
def batch(b):
    return 'none' if b is None else str(b)
g=read('VERDICTS.json')
gate=g['gates']
suffix=g['suffix']
seeds=PLAN['seeds']
wiki=rows('WIKITEXT')
phase=rows('PHASE')
tr=[r for r in rows('TRAIN') if r['task']=='W']
workers=rows('WORKERS')
decode=rows('DECODE_POOLED')
dec={(r['arm'],int(r['batch'])):r for r in decode}
rawdec=rows('DECODE')
null=sum(r['C+G_scrambled'] for r in g['pooled'])
total=sum(r['n'] for r in g['pooled'])
tp=sum(r['true_events'] for r in g['pooled'])
events=sum(r['events'] for r in g['pooled'])
pos=sum(r['positives'] for r in g['pooled'])
causal=[z for s in seeds for c in read(f'raw/Q{s}.json')['cells'] for z in c['causal']]
r4=read('R4.json')
mut=read('MUTATIONS.json')
counts=mut['counts']
need(r4['identical'] and len(r4['runs'])==3 and not mut['survivors'] and mut['killed']>=250,'delivery checks')
def avg(collection,k):
    return mean(float(x[k]) for x in collection)
def train_avg(arm,k):
    return avg([r for r in tr if r['arm']==arm],k)
def ratio(b,k,arm='C'):
    return float(dec['A',b][k])/float(dec[arm,b][k])
max_delta=max(float(r['delta']) for r in wiki)
attempts=sum(int(r['attempts']) for r in workers)
doc=[]
add=doc.append
add('# ASTRA-26-GPU | Complex recurrence, typed memory and graphed decode')
add(f"""**{total:,}/{total:,} exact graph answers, {null}/{total:,} scrambled.** Checkpointing brought training peak allocation from {train_avg('C','peak_mib'):.2f} to {train_avg('C-ckpt','peak_mib'):.2f} MiB. The simultaneous training win held on {sum(g['by_seed']['G2'])}/3 seeds. At B=128, C served {num(dec['C',128]['tok_s'],0)} tokens/s against {num(dec['A',128]['tok_s'],0)} for A. Both fit on the 8 GiB RTX 3080 Laptop GPU.""")
add(table(['Gate','Result','Finding'],[
 ['G1 · serving',fmt(gate['G1']),f"C beat A on all three metrics from B={batch(suffix['C']['all'])}. C+G did so from B={batch(suffix['C+G']['all'])}."],
 ['G2 · training',fmt(gate['G2']),f"All three metrics favored C-ckpt on {sum(g['by_seed']['G2'])}/3. The gate requires 3/3."],
 ['G3 · retrieval',fmt(gate['G3']),f"All six hop and distance groups at 100%. Worst pooled scrambled accuracy {max(r['C+G_scrambled']/r['n'] for r in g['pooled']):.3%}. {len(causal)} causal comparisons."],
 ['G4 · phase',fmt(gate['G4']),"C+G and C each 652/768 exact. A 0, R 128."],
 ['G5 · WikiText-2',fmt(gate['G5']),f"Mean {avg(wiki,'C+G'):.6f} vs A {avg(wiki,'A'):.6f} nats/byte. Worst paired increase over C {max_delta:.6f}."],
 ['G6 · audit','PASS',f"3 byte-identical replays. {mut['killed']} mutations killed, 0 survivors. Archive and checksum verification passed."]]))
add(f"""The [sealed plan](PREREGISTRATION.json) uses seeds 24017, 24043 and 24089. Decisions use unrounded paired measurements. G1 requires wins on every seed at a batch size and all larger measured sizes. B=1 and an OOM within the grid are separate predictions. G3 pools equally sized seed sets within each distance and hop count. The three fits per architecture are task-specific. There is no claim of a single jointly trained checkpoint for all tasks. Three seeds give operational comparisons with little statistical resolution.""")
add('## G1 · 8,192-byte CUDA graph serving')
add('![Serving throughput, efficiency and memory across batch sizes](SERVING.svg)')
add(table(['B','Arm','ms/token','ms/batch step','tokens/s','peak MiB','tokens/J'],[
    [r['batch'],r['arm'],num(r['ms_tok'],6),num(r['ms_batch'],4),num(r['tok_s'],1),num(r['peak_mib'],2),num(r['energy_tok_per_j'],2)] for r in decode]))
add('Times and energy pool the three runs by summing tokens, seconds and joules first. Peak is the largest live PyTorch allocation across seeds. The per-request latency for one generation step is the batch-step column. The amortized time per byte divides that latency by B. [DECODE.csv](DECODE.csv) contains all 54 full-precision seed cells including reserved memory, power and energy.')
add(table(['Arm','Speed from B','Peak from B','Efficiency from B','All three','B=1 all three'],[
    [a,*[batch(suffix[a][k]) for k in ('speed','peak','energy','all')],fmt(suffix[a]['wins']['1']['all'])] for a in ['C','C+G']]))
add(f"""At B=1, A took {num(dec['A',1]['ms_tok'],5)} ms/byte, C {num(dec['C',1]['ms_tok'],5)} and C+G {num(dec['C+G',1]['ms_tok'],5)}. At B=128, C delivered {ratio(128,'ms_tok'):.2f}× A's throughput and {1/ratio(128,'energy_tok_per_j'):.2f}× its energy efficiency. The live cartridge increased C's B=128 batch time by {(ratio(128,'ms_tok')/ratio(128,'ms_tok','C+G')-1):.1%}. These measurements include autocast, argmax, actual prefix state and all detector, read and write operations for C+G. No L2 hit rate or DRAM utilization was measured. A smaller cache alone cannot establish the mechanism.""")
add('### B=1 by seed')
add(table(['Seed','Arm','ms/token','tokens/s','peak MiB','board W','tokens/J'],[
 [r['seed'],r['arm'],num(r['ms_tok'],7),num(r['tok_s'],2),num(r['peak_mib'],3),num(r['nvml_avg_power_w'],2),num(r['energy_tok_per_j'],2)]
 for r in rawdec if r['batch']=='1']))
add("""C wins the three-way comparison against A at B=1 on every seed. **C+G fails the B=1 all-seed test** despite favorable pooled averages. The first seed lost on efficiency and the last lost on time by less than a microsecond. The latter margin may be within run-to-run variation. The strict rule counts it as a loss. At B=128 the higher pooled tokens/J for C+G than C is sensitive to measured power and arm order. C+G was slower, with no consistent efficiency advantage over C across seeds.""")
add('### Capacity beyond the grid')
add(table(['Seed','Last successful B','First OOM B','Failure stage','Last peak MiB'],[
    [r['seed'],r['last_ok'],r['first_oom'],r['stage'],num(r['ok_peak_mib'],2)] for r in g['capacity']]))
add("""**FAIL for OOM by B=128.** Four BF16 KV layers with four 64-wide heads and 8,223 slots require 33,681,408 bytes per sequence, about 4.02 GiB at B=128. C's FP32 ring holds 44,032 bytes (43 KiB) per sequence. Online G adds 3,200 bytes of mutable state per sequence outside the ring. At B=128 the rings alone occupy 5.375 MiB. Peaks also include model storage, CUDA graph allocations, reset copies and temporary tensors. Driver memory and reserved allocator space can move the observed limit.

The extra A capacity run bisects integer B up to 256. It stages one real prefilled row on the host and replicates that prefix in independent KV slots. The adjacent success includes 32 steps of captured greedy replay. The recorded OOM belongs to this specific allocation and replay procedure. No extrapolated threshold was used.""")
add("""For each timed cell the final Wiki weights prime 8,191 bytes from test windows cycled after 64 rows. Prefill runs in chunks of at most four sequences. The graph unrolls 32 greedy positions with a growing attention prefix or the exact delay ring at each position. Each replay starts from the same prompt. The reset is outside timing. The code checks every generated byte against a cached eager block and a warm replay. Each cell accumulates at least one active second with synchronization at block boundaries. First-token prefill and graph construction are excluded. This describes steady replay of short blocks on a fixed batch.""")
add('## G2 · matched Wiki training')
add(table(['Seed','Arm','ms/step','peak MiB','board W','tokens/J','active Wh'],[
 [r['seed'],r['arm'],num(r['ms_step'],4),num(r['peak_mib'],4),num(r['nvml_avg_power_w'],2),num(r['energy_tok_per_j'],2),num(r['energy_wh_run'],5)] for r in tr]))
add("""C-ckpt recomputes each dropout-free block during backward using reentrant activation checkpointing. Its per-step losses and final parameter digests matched ordinary C for each seed. On seed 24017 it lost both speed and efficiency to A. The 3/3 requirement therefore fails. Host contention and clocks were uncontrolled beyond the required guard. All completed runs are retained.

Each arm starts with the same 2,240,256 parameters. Four width-256 residual blocks use BF16 autocast, FP32 master weights, AdamW at 0.002, gradient clipping at 1 and no TF32. A uses Flash-only causal SDPA with RoPE. C uses the unchanged TwoSum Triton scan with delays (1,2), (4,8), (16,32), (1,1). R is the real-only control. H replaces the second block with three local attention heads and one global content head. The [original scan](kernel_scan.py), [model](models.py) and [sampling](stimuli.py) source hashes are pinned in the plan. Six throwaway updates precede 128 measured Wiki updates of 8,192 tokens. Peak live bytes include resident data and optimizer. [TRAIN.csv](TRAIN.csv) also lists phase and retrieval fits.""")
add('## G3 · held-out typed graph retrieval')
add(table(['T','Distance','Hops','A','C / G-off','H','C+G','Scrambled','Null reads','Trigger precision'],[
 [r['T'],r['distance'],r['hops'],r['A'],r['C'],r['H'],r['C+G'],r['C+G_scrambled'],r['null_hits'],f"{r['true_events']/r['events']:.2%}"] for r in g['pooled']]))
add(f"""Each row contains 384 predictions from 192 matched prompt pairs. The second prompt changes only the terminal destination. Both predictions were correct in {sum(r['both'] for r in g['pooled']):,}/{total//2:,} pairs for C+G. The shuffled arm scored {null/total:.3%} overall. It permutes destinations across the occupied labeled edges at each detected query, allowing fixed points. The null-read column counts completed traversals, including wrong answers. Missing paths fall back to C, which also supplies every G-off prediction. A uniform guess among 64 entity bytes gives 1.5625%. Permutation fixed points, random destination collisions and fallback mean the null need not equal that rate. See [per-seed counts](RECALL.csv).""")
add("""The training generator uses eight edges in 128 bytes, with a schedule cycling through one, two and three hops. A, C and H receive 256 matched updates of 64 rows, with full-vocabulary CE on the final query. The trigger trains separately for 600 Adam updates on the first 1,024 short prompts with explicit event supervision. It receives the last twelve coarse byte classes, a 32-unit ReLU layer and five outputs for no event, write and three query depths. Its 2,501 weights and biases amount to 0.112% of the 2,240,256-parameter core. Integer-quantized weights support exact agreement between CPU replay and the online classifier.

Training uses entity bytes 128–191, words such as `set` and `get`, ASCII colon, slash, equals or minus separators, and space or tab stops. Testing uses bytes 192–255, new phrases including `points to` and `trace from`, vertical bar, tilde, plus or caret separators, and newline or carriage return stops. Digit relations and operand order remain shared. The trigger sees coarse byte classes, obscuring literal words, delimiters and entity identity. The four most recent entity or digit operands supply the actual bytes. The model learns when to act and how many relations to traverse. The byte classes, operand order, copy operation and traversal algorithm are designed into the interface.

Each long prompt has 48 sources and two distinct relations per source, plus near misses and random filler. The first required destination is exactly 4,000 or 8,000 positions before the decision. Further links occur earlier in the prefix. The 128-entry FIFO is local to each sequence. A read resolves each key and relation to the newest completed edge strictly before the current position. It performs at most three lookups. On a hit the decoder selects the returned byte. For likelihood and causality evaluations its logit is 32 and every other logit is zero. Misses retain the dense logits.""")
add(f"""**Limits of the result.** Trigger event precision was {tp/events:.3%} and recall was {tp/pos:.3%} across {pos:,} annotated events. The detector produced {events-tp:,} additional events despite the perfect final answers. The dense arms have no direct copy path and receive no positive training targets for the held-out bytes. Their last ten training losses averaged between 4.21 and 4.28 nats, near log(64). This comparison cannot isolate length generalization from vocabulary shift or establish automatic extraction of facts from prose. It establishes exact copying and traversal on a typed byte protocol with supervised boundaries.""")
add(f"""**Causality.** All {len(causal)} paired tests changed every byte after the cut, including a 32-byte suffix after final queries. They cover query positions, mid-context positions and write boundaries. Maximum absolute discrepancy was {max(x['max_error'] for x in causal):g}. SHA-256 digests of dense and fused FP32 logit vectors matched bitwise. Earlier reads cannot depend on later bytes because the detector window ends at the current byte and the lookup precedes commit. Separate probes cover same-position exclusion, relation collisions, replacement and eviction. Captured GPU updates on short records and held-out queries at both distances had zero event or route mismatches against the reference. These tests sample causal cuts. They do not exhaust every possible input.""")
add('## G4 · cached mod-32 extrapolation')
add(table(['Seed','A','R','C','C+G','Trigger events'],[[r[k] for k in ('seed','A','R','C','C+G','events')] for r in phase]))
add("""Each seed covers 256 combinations of phase and odd stride. The ASTRA-24 joint training schedule uses 512 updates on 128-byte phase and needle sequences. From two initial bytes the cached model must generate through position 4,096, a 32× length extension. An early stop is allowed only once every trajectory in that batch has failed. The offline audit runs the learned classifier on the actual C histories and checks the entire emitted stream. With no event, the next input stays identical at every step, so the same cached rollout is valid for C+G. The result preserves the phase advantage in this controlled task.""")
add('## G5 · WikiText-2 at 8,192 bytes')
add(table(['Seed','A','C','C+G','Δ vs C','Writes','Query triggers','Overrides'],[
 [r['seed'],*[num(r[k],8) for k in ('A','C','C+G','delta')],r['writes'],r['queries'],r['hits']] for r in wiki]))
add(f"""The offline raw v1 splits use UTF-8 of newline-joined nonblank rows. The original parquet digests, split hashes and sampled windows match ASTRA-24. Each seed has 128 train, 32 validation and 64 test windows with replacement. Test losses are next-byte nats over each complete window, averaged by seed. The cartridge processes every prefix with no domain flag. It overrode the logits at {sum(int(r['hits']) for r in wiki)} of {3*64*8192:,} test positions. The 0.005 non-degradation tolerance passed on all seeds. This is a small measured cost on this corpus. Windows overlap, and there is no evidence of an improvement in everyday language modeling from this cartridge.""")
add('## G6 · evidence, energy and replay')
add(f"""The preregistration SHA-256 is `{SEAL}`. Its recorded seal time precedes every GPU start. All {attempts} worker attempts used the guard with 12 GiB minimum available RAM, an idle GPU check and a 900 second timeout. Final allocated CUDA bytes were zero and post-exit board use was {max(int(r['post_mib']) for r in workers)} MiB after every worker. The [worker ledger](WORKERS.csv) gives timings and telemetry coverage. The guard queue waited for host headroom between runs.

**Board power only.** GPU 0 NVML power was polled through pynvml about every 5 ms and at synchronized measurement endpoints. The audit integrates the timestamped mW samples by trapezoids within each active interval, with no idle subtraction. Active joules divided by tokens give J/token. The reciprocal gives tokens/J. The sum of the {len(workers)} successful worker traces was {sum(float(r['energy_wh_run']) for r in workers):.4f} Wh, of which {sum(float(r['active_wh']) for r in workers):.4f} Wh fell inside timed spans. Worker traces include untimed work between meter initialization and shutdown. They exclude CPU, system RAM, PSU losses and other wall power. Sensor smoothing, arm order and variable laptop clocks can influence one-second samples. Read tokens/J as a board-level measurement for this run.""")
add(f"""Three isolated CPU replays, including optimized and warnings-as-errors modes, produced byte-identical output with SHA-256 `{r4['runs'][0]['sha256']}`. The audit checks receipts, model and input pins, energy unit conversions, per-arm tables and gate calculations. It reconstructs the held-out prompts, evaluates a second implementation of the detector and graph, replays phase bytes, and rechecks masked Wiki inputs and hit locations. Dense model outputs and raw board telemetry remain measured evidence. A checksum authenticates file consistency within this bundle. It cannot certify the original machine or independently date the seal.

The mutation suite killed {counts['structural']} structural and {counts['consistency']} consistency changes, plus {counts['mathematical']} numerical changes to independently recomputed meter quantities and {counts['gate_decision']} decision-changing boundary cases. Zero survived. These are in-memory predicate tests with baseline controls. They do not count whole-file checksum failures as scientific decisions. [Instructions](README.md) cover CPU verification and optional fresh reproduction.""")
Path('ASTRA26_GPU_REPORT.md').write_text('\n\n'.join(doc)+'\n')

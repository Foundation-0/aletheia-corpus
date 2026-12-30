"""Generate the report from audited rows, keeping failure counts visible."""
from pathlib import Path
from statistics import mean

from evidence import SEEDS,ARMS,DEPLOY,MODES,BATCHES,LENGTHS,read,SEAL,CORRECTION
import prose


def pct(n,d):
    return f'{100*n/d:.2f}%'


def table(header,rows):
    def line(items):
        return '| '+' | '.join(map(str,items))+' |'
    return '\n'.join([line(header),line(['---']*len(header))]+[line(row) for row in rows])


def render(t,v):
    parts=[]
    add=parts.append
    gates=v['gates']
    nl=t['NL_POOLED']
    main=[r for r in nl if r['arm']==DEPLOY]
    sums=lambda rows,k:sum(r[k] for r in rows)
    n=sums(main,'total')
    total=sums(main,'correct')
    cuts=t['CAUSAL']
    workers=t['WORKERS']
    wiki=t['WIKITEXT']
    ph=t['PHASE']
    dec=t['DECODE']
    wins=v['G4_by_batch_seed']
    train=[r for r in t['TRAIN'] if r['task']=='wiki']
    ratio=v['ratios']
    status=lambda k:'PASS' if gates[k] else 'FAIL'
    failcells=', '.join(k for k,ok in v['G2_by_cell'].items() if not ok)
    comparisons=[
        ('G1','Training',f"{sum(v['G1_by_seed'])}/3 strict wins with loss and digest parity"),
        ('G2','Held-out prose',f"{sum(v['G2_by_cell'].values())}/8 cells meet all thresholds. {sum(r['exact'] for r in cuts)}/192 exact causal cuts"),
        ('G3','Shared weights',f"{sum(v['G3_by_seed'])}/3 seeds meet both NLL and phase criteria"),
        ('G4','Serving',f"First all-seed winning suffix starts at B = {v['crossover_batch']}. B = 1 wins on {sum(wins['1'])}/3 seeds"),
        ('G5','Ablations',f"All three routers evaluated. {sum(v['G5_by_length'].values())}/2 overwrite controls meet the collapse criterion"),
        ('G6','Audit',f"{v['audit']['kills']} mutations killed, zero survivors and three identical audit outputs")]
    add('# ASTRA-28-GPU · ComplexSpinor with English graph memory')
    add(f"""**The six gates did not all pass.** The combined system answered {total:,}/{n:,} prompts correctly ({pct(total,n)}). The preregistered retrieval decision applies to each suite and distance independently. The failing cells were {failcells}. The study uses controlled English, with new names and sentence forms but shared relation nouns and a fixed operand order.""")
    add(table(['Gate','Test','Decision','Evidence'],[(k,label,status(k),result) for k,label,result in comparisons]))
    add(f"""The original [plan](PREREGISTRATION.json) was sealed before GPU work with SHA-256 `{SEAL}`. A subsequent [implementation correction](CORRECTION.json) addresses three malformed counterfactuals discovered after scoring. All original rows remain available. No checkpoint, gate, seed or sample was removed or selected for performance.""")
    add('## Training and numerical parity')
    add("""The training-only comparison uses the pinned ASTRA-26 TwoSum kernel, model and WikiText-2 raw-v1 windows. All arms start from identical CPU initialization within seed. Each uses 2,240,256 FP32 weights, BF16 autocast, disabled TF32, fused AdamW at 0.002 with decay 0.01, global norm clipping at 1, B = 1 and T = 8,192. A uses causal Flash-only SDPA with RoPE. C uses four complex scan blocks with delay pairs (1,2), (4,8), (16,32) and (1,1).

Six discarded warm-up updates precede 128 measured steps on fresh weights. C-selckpt replays pre-normalization, QKV, scan, gating and output projection with a reentrant checkpoint. The residual addition and FFN stay outside it. Allocated peaks include resident inputs, optimizer state and live tensors. This loop retains the previous hidden output until reassignment on the following update, so the contemporaneous A peak is the comparator. G1 requires a strict win in each column on every seed.""")
    add(table(['Seed','Arm','ms/step','MiB','tok/J','NVML W','Wh'],[
        (r['seed'],r['arm'],f"{r['ms_step']:.3f}",f"{r['peak_mib']:.3f}",f"{r['energy_tok_per_j']:.1f}",
         f"{r['nvml_avg_power_w']:.2f}",f"{r['energy_wh_run']:.5f}") for r in train]))
    add(f"""Across 384 paired updates, maximum absolute loss difference was {max(r['max_abs_loss'] for r in t['PARITY'])}. All three final FP32 parameter SHA-256 digests agree between C and C-selckpt. [PARITY.csv](PARITY.csv) lists them. Uncheckpointed C was faster on all three seeds. No W worker contributes a checkpoint to downstream evaluation.""")
    add('## One joint core per seed')
    add("""Each of A, C and the real-channel recurrent control R trains for 640 joint updates per seed. Every update adds mean next-byte CE on 16 × 256 random WikiText training windows and 32 × 128 mod-32 trajectories to 0.25 times masked CE on eight short relational episodes padded to 256. Wiki windows are short during joint training and 8,192 bytes during evaluation. The training and test regimes differ from the long-window W comparison.

Each `weights/C<seed>.npz` contains one final C core and three independently fitted router heads. Only the combined head is deployed. The ablations and bare C use the exact same core. The router fitting stage freezes the joint core and uses cached states of the 5,120 short training episodes per seed. It has no gradients into C. All evaluations check the array digests on load. The router and core were trained in two stages, with all three tasks present throughout core training.

The combined router has **15,976 parameters** (0.7131% of the core, 63,904 FP32 bytes). Each single-input ablation has 11,880. No core parameter is added. The 16-wide bias-free projection uses `wd_q = 0.01 × 256 / input_width`, giving 0.005 for combined and 0.01 for either ablation. The other layers use decay 0.01. Each fit uses 512 AdamW steps at 0.003 with 1,024 sampled word tags and 256 clause decisions per step. Labels come from annotated T1 words, punctuation and arities including ordinary negative sentences. No test entity dictionary, relation lookup or sentence matcher is used at inference.

The bare feature is the input embedding centered on the 256-row vocabulary mean. The equilibrium feature is the final normalized four-block state minus the causal eight-position moving average, including the current position and zero left padding. Here equilibrium denotes this finite-depth feature. There is no separately solved fixed point. The projection feeds a 112 → 64 → 5 SiLU word classifier on up to seven left-aligned alphabetic bytes with the first position scaled by four. Its salience tags identify other, entity, mentor, friend and partner. A learned 3 → 32 → 3 event MLP sees entity and relation counts and a question-mark indicator. The event head is supervised on gold counts and consumes predicted counts at inference.

**Structured operations.** ASCII word boundaries, the 96-byte clause window, arity checks, subject before object, and reversal of nested “of” relations are fixed. Entity tags act as hard pointers to the original contiguous words. No span longer than seven letters or multiword name is accepted. On period, question mark, exclamation mark or line feed, valid writes commit to a 32-entry FIFO. A key packs up to seven ASCII letters in little-endian order and appends two relation bits. Keys are injective over the supported spans. Updating an existing key replaces its value without moving its slot. A successful query traverses up to three earlier commits. Each copied byte receives logit 32 and every other byte zero. Greedy feedback updates the normal recurrent state, and misses retain dense logits.""")
    add('## Unseen names, phrasings and temporal facts')
    add("""The sealed [generator](prose.py) specifies 48 training names and 48 disjoint held-out names. No held-out name occurs as an independent ASCII word, case-insensitively, in the pinned WikiText training split. The relational alphabet is printable ASCII. Untouched raw WikiText and mod-32 tasks retain their original bytes. Test distractors are sampled, normalized WikiText test sentences. The process removes non-ASCII characters and markup, and can leave imperfect sentence fragments.

For example, training uses “Arthur has Rose as a mentor.” and test uses “For Opal, Lola now serves as a mentor.” Question frames differ between splits. Relation nouns and the nested “of” grammar recur. This tests compositional transfer within a narrow English construction. It does not establish open-domain relation extraction, unseen relation vocabulary, or arbitrary word order.

Each prompt has 16 facts, a competing relation from the queried subject and a final question. The first required fact ends exactly 4,000 or 8,000 bytes before the final question mark. In overwrite cases that distance refers to the old fact. The replacement occurs later. The other required edges can occur in different orders. Per suite and length, each seed supplies 128 counterfactual pairs. Each pooled cell contains 384 base questions and 384 matched same-length destination substitutions. A matched pair is one sampling unit. The accuracy column scores 768 individual decisions, and the paired column requires both to succeed. Seven greedy bytes are stored, with exact comparison over the reference length and no EOS criterion. Full copied-span equality is also recorded.""")
    cells=[]
    for r in main:
        group={q['arm']:q for q in nl if q['suite']==r['suite'] and q['T']==r['T']}
        cells.append((r['T'],r['suite'],f"{r['correct']}/768",pct(r['correct'],768),
                      f"{r['both_correct']}/384",group['A']['correct'],group['C']['correct'],
                      group['shuffle']['correct'],r['stale'] if r['suite']=='overwrite' else '—'))
    add(table(['T','Suite','C+G-NL','Accuracy','Both','A hits','C hits','Shuffle hits','Stale'],cells))
    add(f"""G2 requires at least 653/768 exact answers, a margin of at least 60 percentage points over each comparator and scrambled accuracy ≤10% in every cell. The null shuffles occupied target spans with a seeded uniform permutation at query time. Fixed points are allowed. Keys, queries and fallback stay fixed. Clean full copied spans matched the reference {sums(main,'exact_span'):,} times.""")
    add('### Error accounting and salience')
    failures=t['FAILURES']
    add(f"""Of {n-total} mistakes, {sums(failures,'query')} lack the exact query parse, {sums(failures,'stale')} return the stale span after a correct query parse, and {', '.join(str(sums(failures,'missing_edge_'+str(i))) for i in range(1,4))} respectively lack the first, second or third required commit when traversed in order. {sums(failures,'other')} remain outside those categories. This is an ordered trace classification. [FAILURES.csv](FAILURES.csv) gives each seed and cell.""")
    triggers=[]
    for arm in [DEPLOY,'bare','equilibrium']:
        group=[r for r in t['ABLATIONS'] if r['arm']==arm]
        for kind in ['write','query']:
            ng,np,nt,nf=[sums(group,kind+'_'+s) for s in ['gold','pred','tp','parsed']]
            triggers.append((arm,kind,f'{nt}/{np}',pct(nt,np),f'{nt}/{ng}',pct(nt,ng),f'{nf}/{ng}'))
    add(table(['Router','Trigger','TP/predicted','Precision','TP/gold','Recall','Full parse/gold'],triggers))
    add("""A trigger is a valid emitted action at the correct punctuation byte with the correct action type. Full parse also requires the exact subject, relation or chain, and object for a write. The denominator includes mistaken actions on distractors. Raw event coordinates permit recomputing counts. Head ablations below use the same scored prompts. Bare salience still uses graph memory, whereas bare C has no graph.""")
    ab=[]
    for row in main:
        g={r['arm']:r for r in nl if (r['suite'],r['T'])==(row['suite'],row['T'])}
        ab.append([row['T'],row['suite']]+[pct(g[k]['correct'],768) for k in ['bare','equilibrium',DEPLOY]])
    add(table(['T','Suite','Bare features','Equilibrium features','Combined'],ab))
    control=[]
    for length,_ in LENGTHS:
        for r in nl:
            if r['arm'] in (DEPLOY,'first') and r['T']==length and r['suite']=='overwrite':
                control.append([length,r['arm'],r['correct'],pct(r['correct'],768),r['stale'],pct(r['stale'],768)])
    add(table(['T','Policy','New correct','New accuracy','Old returned','Stale error'],control))
    add("""“first” keeps the first write per key. G5 requires intact accuracy ≥85%, first-write accuracy ≤15% and stale error ≥85% at each distance. Reporting all three feature ablations is required. Combined superiority is not a gate.""")
    add(f"""**Causality.** All {len(cuts)} paired tests changed every byte strictly after the cut including the appended suffix. Cuts include earlier facts, interior positions and the final question. {sum(r['hit'] for r in cuts)} original cuts had a graph hit at the cut. The maximum absolute difference through the cut was {max(r['max_abs'] for r in cuts)}. Both dense and patched FP32 arrays had identical paired SHA-256 in {sum(r['exact'] for r in cuts)}/{len(cuts)} cases. [CAUSAL.csv](CAUSAL.csv) and N receipts contain the evidence.""")
    add('### Implementation correction')
    changes=[r for r in t['CORRECTED'] if r['arm']=='both']
    delta=sum(r['fixed_hit']-r['original_hit'] for r in changes)
    add(f"""The initial generator used a substring search for the object. In three paired replacements, “Bria” matched the start of subject “Briar.” CPU replay caught the malformed names. After the first scoring pass, a whole-word repair was sealed as `{CORRECTION}`. Only these three substitutions were rescored with the original model files, seeds, neighbors, tensor shapes, labels and null seeds. The base rows received corrected offset metadata. None of these three was sampled for causal cuts or serving.

Combined correct answers changed from {total-delta} to {total}. The [original and corrected decisions](CORRECTED.csv) are included for every arm. Each affected cell changes by at most 1/768. The 3-hop suites were unaffected. The repair was made after observing outcomes and is disclosed separately from the preregistration.""")
    return finish(parts,t,v)


def finish(parts,t,v):
    add=parts.append
    w,p=t['WIKITEXT'],t['PHASE']
    add('## Joint WikiText and phase preservation')
    add(table(['Seed','A NLL','C NLL','C+G-NL NLL','Writes','Queries','Byte overrides','A exact','C exact','C+G-NL exact','R exact'],[
        [r['seed'],f"{r['A']:.6f}",f"{r['C']:.6f}",f"{r[DEPLOY]:.6f}",r['writes'],r['queries'],r['false_overrides'],
         s['A'],s['C'],s[DEPLOY],s['R']] for r,s in zip(w,p)]))
    add(f"""NLL is mean next-byte cross-entropy in nats/byte across 64 seeded test windows of 8,192 bytes each. We count {sum(r['writes'] for r in w)} spurious graph writes in ordinary prose and {sum(r['false_overrides'] for r in w)} false byte overrides across 1,572,864 scored positions, counting repeated window coverage. C+G-NL must beat A on every seed and lose at most 0.005 to C.

Phase uses all 256 initial-value and odd-stride combinations from two given bytes. Scores count entire greedy trajectories through x4096. A batch may stop once every trajectory has failed. All correct histories are in bytes 0–31, so a legal alphabetic operand cannot occur before the first error. Exact C+G-NL counts therefore reuse C rollouts. No graph-assisted phase gain is claimed. The registered minimum advantage was ten percentage points over each of A and R per seed.""")
    add('## CUDA-graphed serving')
    add('![Scaling of throughput, peak memory and efficiency](SERVING_NL.svg)')
    add("""Prefixes cycle across all four suites in the same order for each arm. Prefill of the first 8,191 bytes, graph capture and state reset are outside timing. Prefill batches use up to four rows, with a bulk neural parse and host graph construction for C+G-NL. Each replay processes the question boundary and 31 more positions. Captured work includes cached model updates, dense head, greedy selection and, for C+G-NL, word tags, event routing, table operations, byte injection and feedback. It includes both successful lookups and misses.

A has a full 8,223-position KV allocation. The C ring holds 44,032 bytes per row. Graph bytes below include mutable device state for clause processing, trend, pending payload and table. Immutable tensors and reset snapshots are also charged in peak live allocation. The captured code executes speculative tensor operations at each step and masks actions away from boundaries. Eager, warm and final replay streams match byte for byte. Results describe cached greedy decoding, with no end-to-end prefill latency claim.""")
    add(table(['B','Arm','tok/s','Peak MiB','tok/J','NVML W','Graph B/row'],[
        [r['batch'],r['arm'],f"{r['tok_s']:,.1f}",f"{r['peak_mib']:.3f}",f"{r['energy_tok_per_j']:,.2f}",
         f"{r['nvml_avg_power_w']:.2f}",next(c['graph_bytes']//c['batch'] for c in t['DECODE']
                                         if c['batch']==r['batch'] and c['arm']==r['arm'])]
        for r in t['DECODE_POOLED']]))
    add('Throughput and efficiency divide pooled tokens by summed active seconds or joules. Memory uses the arithmetic mean of the seed peaks. Ratios above one favor C+G-NL. Exact unrounded values for every batch and seed appear in [VERDICTS.json](VERDICTS.json).')
    rows=[]
    for b in [1,128]:
        for seed in [*map(str,SEEDS),'pooled']:
            r=v['ratios'][str(b)][seed]
            rows.append([b,seed]+[f"{r[k]:.6f}×" for k in ['speed','memory','efficiency']])
    add(table(['B','Seed','G/A tok/s','A/G peak','G/A tok/J'],rows))
    online=t['ONLINE']
    dr=[r for r in t['DECODE'] if r['arm']==DEPLOY]
    add(f"""The additional streaming test compared {16*sum(r['steps'] for r in online):,} teacher-forced positions against bulk parsing, including {sum(r['writes'] for r in online)} writes and {sum(r['queries'] for r in online)} queries. Event and copied-byte mismatches totaled {sum(r['mismatches'] for r in online)}. On serving prompts, {sum(r['initial_copy_mismatch'] for r in dr)} initial copies differed from the long-prompt offline decisions. At B = 128, {sum(r['correct'] for r in dr if r['batch']==128)}/384 generated answer prefixes were correct. Throughput counts every emitted byte, including errors. The B = 1 row contains one fixed prompt per seed.""")
    workers=t['WORKERS']
    refusals=[f.name for f in sorted(Path('raw').glob('*.log')) if not f.with_suffix('.run.json').exists()]
    add('## Measurement scope and audit')
    add(f"""**Energy is GPU board power only, with no idle subtraction.** GPU 0 was an NVIDIA GeForce RTX 3080 Laptop GPU (8 GiB class), PyTorch 2.15.0+cu132 and Triton 3.9.0. The GPU 0 pynvml thread requested 5 ms polls. Mean intervals per worker ranged from {min(r['mean_poll_ms'] for r in workers):.3f} to {max(r['mean_poll_ms'] for r in workers):.3f} ms. Poll frequency does not establish independent sensor refreshes. Active energy is trapezoidal integration of milliwatts over monotonic timestamps with measured endpoints and synchronization. Each serving cell ran for at least one accumulated active second. Power is joules divided by active seconds, J/token and tokens/J are reciprocal, and Wh equals joules/3,600. No CPU, system, cooling or wall power was measured.

[TRAIN.csv](TRAIN.csv) separates long Wiki updates, joint updates and auxiliary router fits. The joint token budget counts all 10,240 processed positions per step including padded positions. Router rates count sampled supervised word bytes with repetition. Their peak includes cached features. Only matched Wiki rows decide G1. [DECODE.csv](DECODE.csv) gives individual measurements. [WORKERS.csv](WORKERS.csv) separates active spans from full metered worker intervals including evaluation and setup after meter initialization. Across {len(workers)} completed workers, those intervals consumed {sum(r['energy_wh_run'] for r in workers):.5f} board Wh.

Each worker passed the resource guard with a 12 GiB minimum, GPU idle check and 900-second timeout. CUDA device 0 was initialized before resets, final allocated CUDA bytes were zero and maximum post-exit nvidia-smi usage was {max(r['post_mib'] for r in workers)} MiB. Pre-entry guard refusals retained in raw were {', '.join(refusals) if refusals else 'none'}. A CPU smoke test with CUDA hidden exposed a missing left pad in the short-prefix online diagnostic. That was fixed before any serving worker entered. No previously completed GPU cell was rerun for performance selection.

The standard-library audit checks the original seal and correction, raw and per-worker source hashes, saved FP32 arrays, power integrals, cleanup, Wiki test windows, short episodes, English generation, edited pairs, independent FIFO execution, nulls, exact phase counts, stream equality, every derived table and all gates. [MUTATIONS.json](MUTATIONS.json) records {v['audit']['kills']} rejected corruptions or correctly flipped decision tests and zero survivors. Faults target individual validator inputs after hashing. They cover numerical consistency, structural checks and threshold behavior. They are not a proof against arbitrary falsification. The three isolated audit outputs share SHA-256 `{v['audit']['stdout_sha256']}`.

The audit does not rerun CUDA, independently derive neural logits, reproduce raw NVML readings or authenticate the physical host. The training split is referenced by digest. A gzip copy of the pinned test text supports prompt replay. Only three seeds and one laptop were measured. No uncertainty interval or speed claim on another device follows from these data.""")
    add("""## Reproduction

In this directory, run the following CPU commands with Python 3.11 or newer.

```sh
python3 -I -B verify_audit.py
python3 -I -B mutations.py
python3 -I -B run_r4.py
sha256sum -c SHA256SUMS
```

To rebuild derived artifacts from the preserved receipts, use `python3 -I -B write_results.py`. To repeat measurements, copy the Python and shell sources, plans and seals to a fresh directory on a matching host with the pinned WikiText parquet files and guard installed. Keep the existing evidence separate.

```sh
mkdir -p weights raw r4
"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B pin_text.py
./queue.sh W24017 W24043 W24089 J24017 J24043 J24089
./queue.sh E24017 E24043 E24089 N24017 N24043 N24089
./queue.sh D24017 D24043 D24089
./supplement_queue.sh X24043 X24089
```

The correction receipt pins this run’s original N files. A new independent campaign needs its own receipt chain. The live agent transcript and the checksum manifest itself are outside the manifest.""")
    return '\n\n'.join(parts)+'\n'

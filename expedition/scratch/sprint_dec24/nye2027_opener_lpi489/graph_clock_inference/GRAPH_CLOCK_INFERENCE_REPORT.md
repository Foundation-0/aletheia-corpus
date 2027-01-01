# Centered signed walks for associative recall and parallel unmasking

**Synthetic exact-operator benchmark · CPU only.** With 32 live keys in 640 bytes, four-hop recall stayed at 100% through 4,096 writes. A packed lookup table tied it and won under overflow.
On biased 16-site blocks with one score spike, the walk recovered every token. Two wrong links defeated it on every block. All IDs, write decisions and candidate constraints were supplied. No model training, language extraction, L2 residency or serving speed was measured.

## What fails

- Dense causal softmax compares every prefix pair, hence $\Theta(L^2)$ prefill and $\Theta(L)$ KV storage and work per new token at fixed width. A finite recurrent state must distinguish the live bindings. For $K$ known keys with $2V$ possible signed values each, exact arbitrary lookup needs at least $K\log_2(2V)$ bits. Two maps sharing a state disagree on some query. See also [Jelassi et al. on copying](https://arxiv.org/abs/2402.01032).
- An additive memory retains stale outer products. A [delta update](https://arxiv.org/abs/2102.11174) fixes unit key $k$ but changes another read $q$ by $(q^\top k)(v-M^\top k)$. Orthogonal keys avoid this. One error can redirect all later hops or lose a distant constraint. A fixed linear recurrence also lacks a key-dependent erase step. An SSM can still be exact on a bounded workload.
- For a fair opposite pair, independent samples violate parity with probability $1/2$. On a connected fair $m$-site chain only two assignments work, so failure is $1-2^{1-m}$. A common tie break always fails on the opposite pair. Exact non-tied marginal modes would agree with hard parity. Here the unaries are noisy local scores.
- The [24-site oracle](../../grok_swarm_lpi487/maiden_research_run/oracle_block_unmask_gate.py) measures top-eight **set symmetric difference**. Four swaps give $8\to0$. Direct ranking by $x/\gamma$ also gives zero with exact separating gap $141077/135360$. Subtracting the mean preserves order. This fixture tests gain correction, separate from parity.

## One operator and its guarantee

Store the latest authorized $i\mapsto(f(i),s_i)$ with $s_i\in\{-1,1\}$. The walk starts at $(i,+1)$ and advances $(j,p)\mapsto(f(j),p s_j)$. Missing keys stop the walk.
For scores $h_i$, carry the product $t$ and sums $(U,V,W)=\sum_i(p_i,h_i,p_i h_i)$ over visited sites, using **incoming** prefix signs $p_i$.
Concatenating two path segments gives $(tt',U+tU',V+V',W+tW')$. Every suffix sign gains factor $t$, proving associativity. Recall needs only the endpoint and product. A block uses the same prefix products and three reductions.

**Theorem.** If every required source is retained, a $d$-step read returns its exact current signed destination after any number of overwrites. On an ordered $m$-cycle with $x_i\in\{-1,1\}$ and $x_{i+1}=s_i x_i$, reject $t=-1$. Otherwise use the vector $p$ of incoming signs and set

$Q=mW-UV,\qquad \hat x=p\,\operatorname{sign}(Q).$

If $Q=0$, choose the orientation by the sign of $W$, favoring $+1$ if both vanish. This minimizes $\min_b\|h-b\mathbf1-a x\|_2^2$ over feasible binary $x$ for every fixed $a>0$.

**Proof.** Replacing one keyed row leaves all others intact. Induction on hops gives destination $f^d(i)$ and product $\prod_{j=0}^{d-1}s_{f^j(i)}$. Cycle closure requires $x_0=t x_0$. For $t=+1$ the two solutions are $x=r p$ with $r=\pm1$.
Eliminating $b$ centers with $C=I-\mathbf1\mathbf1^\top/m$. The only term depending on $r$ is $-2ar\,p^\top C h=-2arQ/m$, proving the rule.

With $D=\mathrm{diag}(p)$ and mirror $\theta=2C-I$, $(I-D\theta D)/2=pp^\top/m$. This projector removes the part of $Ch$ orthogonal to $p$ and returns $pQ/m^2$. A score error $e$ cancels exactly when $p^\top Ce=0$.
For both sign classes present, $Q=2n_+n_-(\bar h_+-\bar h_-)$, grouping by $p$. If $h=b\mathbf1+a r p+\eta$, recovery follows whenever $|\bar\eta_+-\bar\eta_-|<2a$. Thus $\|\eta\|_\infty<a$ suffices uniformly. Equality can erase all signal with $\eta=-a r p$. A constant $p$ confounds orientation with bias. The tie fallback has no bias guarantee.

## A · Adversarial overwrites

128 streams per row. Each has $K$ random IDs from 1–511 on a randomly signed ring. Half start with a wrong target and reversed sign and receive one final correction each. Interior writes replay those stale bindings at random, interspersed with one write per remaining key. Query every key in shuffled order. Cells give **one-hop/four-hop signed endpoint accuracy (%)**.

All methods retain 640 bytes per stream. Walk uses 160 sorted uint16/int16 rows, rejects new keys when full and still revises residents. At capacity $S$, reads cost $O(d\log S)$ and new insertions $O(S)$. State uses $4S$ bytes independent of $L$ at fixed $S$.
Window searches the newest 160 events. Direct packs 512 ten-bit entries. Add and Delta use FP32 $16\times10$ matrices, fixed unit random sign keys and bipolar destination bits plus sign. Updates are $kv^\top$ or $k(v-M^\top k)^\top$ added to $M$. Reads threshold each bit and feed back the predicted ID.

| seed | L | K | state_bytes | Add | Delta | Window | Direct | Walk |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 28 | 256 | 32 | 640 | 0.15/0.29 | 14.75/0.32 | 81.18/42.46 | 100/100 | 100/100 |
| 103 | 256 | 32 | 640 | 0.42/0.54 | 13.77/0.34 | 82.42/46.63 | 100/100 | 100/100 |
| 489 | 256 | 32 | 640 | 0.12/0.22 | 14.43/0.20 | 82.42/46.04 | 100/100 | 100/100 |
| 28 | 1024 | 32 | 640 | 0.05/0.27 | 13.23/0.15 | 57.01/10.01 | 100/100 | 100/100 |
| 103 | 1024 | 32 | 640 | 0.15/0.34 | 12.57/0.07 | 57.93/9.81 | 100/100 | 100/100 |
| 489 | 1024 | 32 | 640 | 0.20/0.07 | 12.99/0.32 | 56.93/9.77 | 100/100 | 100/100 |
| 28 | 4096 | 32 | 640 | 0.15/0.15 | 11.77/0.29 | 51.86/6.10 | 100/100 | 100/100 |
| 103 | 4096 | 32 | 640 | 0.29/0.15 | 12.33/0.24 | 51.66/5.52 | 100/100 | 100/100 |
| 489 | 4096 | 32 | 640 | 0.07/0.24 | 12.06/0.22 | 51.54/5.37 | 100/100 | 100/100 |
| 28 | 4096 | 192 | 640 | 0.06/0.07 | 2.80/0.09 | 50.79/6.72 | 100/100 | 83.33/47.86 |
| 103 | 4096 | 192 | 640 | 0.12/0.13 | 2.84/0.09 | 50.91/6.83 | 100/100 | 83.33/47.88 |
| 489 | 4096 | 192 | 640 | 0.09/0.11 | 2.76/0.08 | 50.79/6.69 | 100/100 | 83.33/48.14 |

At $K=192$ the admitted 160 keys are a uniform subset. Four distinct sources must survive, giving expected accuracy $\binom{160}{4}/\binom{192}{4}\approx47.92\%$. Prefer Direct for this small known vocabulary. Keyed replacement explains the recall win over event storage. A deduplicating KV with the same admissions would tie.

## B · Parallel binary unmasking

4,096 blocks per row, $m=L$. Each method gets the same three int8 buffers for frozen scores, supplied signs and decisions. Cyclic order is implicit. True signs $s_i=y_i y_{i+1}$ reveal all but **one orientation bit**. The walk stores prefix signs in the output, with $O(m)$ work and int32 reductions. Here $|Q|\le2m^2\|h\|_\infty\le14{,}336$.

Use $h=b\mathbf1+3y+\eta$ with independent uniform integer noise in $[-2,2]$ unless specified. Pair has opposite labels and $b=\pm6$. Mixed uses fair nonconstant labels and integer $b$ uniform on $[-8,8]$.
Skew uses a 15–1 split, $b=0$ and noise in $[-9,9]$. Wrong uses Mixed labels, $b=0$ and flips the two supplied signs bounding half the cycle. Spike uses an 11–5 split, $b=\pm8$, noise in $[-1,1]$ and one random $\pm16$ shock. Its class-mean error gap is at most $2+16/5<6$.

Full takes unary modes, favoring $+1$ at zero. Conf first commits $|h_i|\ge3$, then any remaining modes without rescoring. They give identical labels. Demean takes local modes after centering. Anchor propagates the sign of the largest-magnitude unary. Raw propagates the sign of $W$. Walk uses $Q$.
Cells give **token accuracy % / blocks violating any true edge %**. Throughput is committed tokens divided by total logical block passes. The final column covers all methods except Conf. Each commits the full block in one pass.

| seed | case | L | state_bytes | Full & Conf | Demean | Anchor | Raw | Walk | Conf tok/step | Walk tok/step |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 28 | pair | 2 | 6 | 50/100 | 100/0 | 100/0 | 100/0 | 100/0 | 1.44 | 2.00 |
| 103 | pair | 2 | 6 | 50/100 | 100/0 | 100/0 | 100/0 | 100/0 | 1.43 | 2.00 |
| 489 | pair | 2 | 6 | 50/100 | 100/0 | 100/0 | 100/0 | 100/0 | 1.42 | 2.00 |
| 28 | mixed | 16 | 48 | 67.96/85.84 | 97.55/18.85 | 100/0 | 98.41/0 | 100/0 | 8.62 | 16.00 |
| 103 | mixed | 16 | 48 | 67.41/85.72 | 97.27/19.75 | 100/0 | 98.17/0 | 100/0 | 8.65 | 16.00 |
| 489 | mixed | 16 | 48 | 68.06/85.30 | 97.22/19.29 | 100/0 | 98.05/0 | 100/0 | 8.62 | 16.00 |
| 28 | skew | 16 | 48 | 66.01/99.73 | 54.10/100 | 99.93/0 | 98.68/0 | 82.03/0 | 8.03 | 16.00 |
| 103 | skew | 16 | 48 | 65.96/99.90 | 54.14/100 | 99.90/0 | 98.61/0 | 82.93/0 | 8.04 | 16.00 |
| 489 | skew | 16 | 48 | 65.67/99.85 | 53.96/100 | 99.93/0 | 98.56/0 | 82.64/0 | 8.03 | 16.00 |
| 28 | wrong | 16 | 48 | 100/0 | 97.31/19.78 | 50/100 | 50/100 | 50/100 | 8.00 | 16.00 |
| 103 | wrong | 16 | 48 | 100/0 | 97.31/19.41 | 50/100 | 50/100 | 50/100 | 8.00 | 16.00 |
| 489 | wrong | 16 | 48 | 100/0 | 97.39/18.75 | 50/100 | 50/100 | 50/100 | 8.00 | 16.00 |
| 28 | spike | 16 | 48 | 50.46/100 | 90.17/74.78 | 74.63/0 | 75.83/0 | 100/0 | 16.00 | 16.00 |
| 103 | spike | 16 | 48 | 50.05/100 | 89.90/75.76 | 74.49/0 | 74.34/0 | 100/0 | 16.00 | 16.00 |
| 489 | spike | 16 | 48 | 50.08/100 | 90.12/75.10 | 74.27/0 | 74.37/0 | 100/0 | 16.00 | 16.00 |

On Mixed at seed 28, counting only tokens in feasible blocks gives Full 2.27, Conf 1.22 and Walk 16 per step. Anchor ties Walk here. On Skew, one noisy site controls the minority mean. Anchor and Raw both beat Walk. Wrong preserves cycle parity while forcing half the labels wrong. Feasibility cannot certify the edges or the orientation.

**CPU cost.** Median ns/block over 33 timed batches per case (11 per seed after warmup, rotating method order). These are amortized NumPy decoder costs. Full is faster. One logical pass still requires a scan and reductions for Walk.

| case | Full | Conf | Demean | Anchor | Raw | Walk |
|---|---:|---:|---:|---:|---:|---:|
| pair | 1 | 38 | 16 | 34 | 20 | 45 |
| mixed | 3 | 219 | 27 | 70 | 49 | 81 |
| skew | 3 | 231 | 27 | 72 | 50 | 82 |
| wrong | 3 | 282 | 27 | 68 | 50 | 82 |
| spike | 3 | 47 | 27 | 69 | 47 | 83 |

## Reproduction and scope

Run `taskset -c 2 uv run --offline --no-project --with numpy==2.6.0 python -B bench_graph_clock_infer.py`. Core 2, i9-11900H, Python 3.13.18, one thread. PCG64 seeds use `[seed,1,L,K]` for A, `[seed,2,case_index]` in table order from zero for B and `[103,16]` for keys.
`state_bytes` counts persistent payload, excluding allocator overhead, temporary arrays, replay fixtures and the matrices’ shared 32 KiB read-only feature table. Peak memory and model forward costs are outside the comparison.

[Standalone checks](bench_graph_clock_infer.py) (`--check`) import no project code. Integer matrix powers verified 3,240 walks. Exhaustive assignments for lengths 2–6 and ternary scores verified all 55,980 cycles, including 27,990 infeasible cases. Rational ranking reproduced 8/0. Delta also passed a 16-orthogonal-key overwrite control.

## Proposed integration

- **siliconcordat/kernels** is the requested target. The [local #103 snapshot](../../codex_ultra_blitz_dec29/kernels103_graph_intelligence/RAW_KERNELS_103.md) names Moissanite-Labs/kernels. Use [#102’s ledger](../../codex_ultra_blitz_dec29/astra47_gpu_pretrained_graph_epigate_256k/ledger47.cu) as the porting reference. In `step` reserve bit 61 for sign with 56-bit IDs. Replace it on every overwrite, mask rank reads to five bits and XOR signs on traversal. Keep authorization separate. Replay actual versus annotated bindings and gates at 32 slots, recording first broken hops.
- **Moissanite-Labs/diffusion** at `b202a26`. In [`generate`](../../emad_physics_lpi486/moissanite_diffusion/dllm/run_open_dcoder.py#L168) orient the top two candidates by a fixed label convention and subtract logits after `model.forward`. Before `pos[selected]`, commit verified cycles together, respect prior pins and defer conflicts. Compare against PACT at equal forward budgets with estimated edge errors.
- **emad-ii/physics [#4](https://github.com/emad-ii/physics/pull/4)** at `25c20f4`. Encode the logit sum and difference as $z=u+ih$. At $s=-1$, `SignedLimit.even z + s·SignedLimit.odd z` conjugates $z$, swapping the logits. Add a Lean lemma conjugating `theta` by $D$ and prove the projector identity alongside `Alike.metricMirror_iff`. `ClockProjection.signed_clock` classifies cubic branches and `EightCurrent.observe_K` concerns hidden-current cancellation. The finite walk theorem above is independent of both.

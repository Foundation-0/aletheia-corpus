# SOP-25 × SOP-27 Forensic Why-Peel — CDQI 1M Live RTX 3080 Run

**Artifact:** `gpu_run_r1/cdqi_1m_gpu_results.json` (679,688 B, schema `cdqi-1m-v1`, run_id `20261226T230915Z-349509-13023`, GPU `NVIDIA GeForce RTX 3080 Laptop GPU`, finalized=true, guard_rc=0, post_exit_mib=2)
**Verdict under analysis:** `status: KILL` — gates 8/9 PASS (`causal, shuffled_null, ane, wd, resource, advantage, w4, mechanisms`), `baseline_fit: FALSE`.
**Analyst posture:** adversarial verification, CPU-only, read-only on sealed inputs. No GPU jobs run, no sealed file modified.

**Operational definitions used** (SOP-25/27 are not reproduced in the prompt, so I fix them explicitly): SOP-25 Expectation-Mismatch Inversion = restate the preregistered expectation, exhibit the exact mismatch, and invert the interpretation accordingly. SOP-27 T1–T4 sieve per why-layer: **T1 Trace** (verbatim numbers), **T2 Mechanism** (exact code path), **T3 Eliminate** (rule out alternative causes with evidence), **T4 Transmute** (bedrock cause + minimal falsifying experiment).

---

## 0. Headline inversion (SOP-25)

**Preregistered expectation** (`CDQI_1M_PREREG.md`, Decision rule): every primary arm reaches ≥50% macro at L=128 ("Fit and nulls" gate); *then* CDQI must beat the best baseline by ≥10 pp at 8× and 16× ("Extrapolation"). The design assumes converged baselines as the comparison floor.

**Observed mismatch:** all three baselines ended at **chance-level** loss and accuracy at L=128 (macro 0.105–0.157 vs required ≥0.50; last_loss 2.35–2.83 vs computed chance 2.832). CDQI itself passed fit (macro 0.809/0.803).

**Inverted interpretation:** this run did **not** measure "CDQI vs baselines at equal fit." It measured **trainability at a fixed 3.15M-token budget**. The `advantage` and `mechanisms` gates PASS, but they compare a converged arm against unconverged ones. CDQI's *absolute* OOD numbers are genuine single-arm achievements; the *comparative* architectural claim is confounded by `baseline_fit: false`. KILL is the protocol working as designed ("A valid failed hypothesis is KILL"), not a run integrity failure — every integrity, causality, telemetry, and exactness check passed.

---

## 1. Q1 — Why did `baseline_fit: false` fail?

### 1.1 Exact preregistered threshold

`validate_cdqi_1m.py`, inside `replay()`:

```python
gates["baseline_fit"] &= r["dense"]["128"]["macro"] >= 0.50
```

applied only for `arm in ARMS` = (`llama_rope`, `alibi`, `qwen4_hd`, `cdqi`) — the two controls are **not** gated. `macro` is the unweighted mean of the four task accuracies (`recall`, `state`, `induction`, `overwrite`) at L=128, 64 samples/task, FP32. Prereg wording: *"Every primary reaches ≥50% macro at 128."*

Chance levels: recall/induction/overwrite have 32 classes (1/32 = 0.03125), state has 4 (0.25) → **chance macro = (3·0.03125 + 0.25)/4 = 0.0859**.

### 1.2 Verbatim per-arm results at L=128 (both seeds)

| arm | seed | macro@128 | recall | state | induction | overwrite | last_loss |
|---|---|---:|---:|---:|---:|---:|---:|
| llama_rope | 370 | 0.1229 | 0.105 | 0.248 | 0.091 | 0.047 | 2.7850 |
| llama_rope | 371 | 0.1053 | 0.074 | 0.236 | 0.068 | 0.043 | 2.7424 |
| alibi | 370 | 0.1079 | 0.062 | 0.248 | 0.070 | 0.051 | 2.8281 |
| alibi | 371 | 0.1047 | 0.055 | 0.240 | 0.073 | 0.051 | 2.8003 |
| qwen4_hd | 370 | 0.1501 | 0.121 | 0.246 | 0.112 | 0.121 | 2.3521 |
| qwen4_hd | 371 | 0.1566 | 0.129 | 0.254 | 0.130 | 0.113 | 2.3753 |
| **cdqi** | 370 | **0.8086** | 1.000 | 0.234 | 1.000 | 1.000 | **0.4268** |
| **cdqi** | 371 | **0.8034** | 0.992 | 0.246 | 0.995 | 0.980 | **0.4651** |
| no_csot (control) | 370 | 0.7993 | 1.000 | 0.236 | 1.000 | 0.961 | 0.5823 |
| no_csot (control) | 371 | 0.7876 | 1.000 | 0.252 | 1.000 | 0.898 | 0.4982 |
| no_delay (control) | 370 | 0.1437 | 0.090 | 0.248 | 0.112 | 0.125 | 2.4518 |
| no_delay (control) | 371 | 0.1561 | 0.141 | 0.244 | 0.122 | 0.117 | 2.3928 |

`baseline_fit` = FALSE because llama_rope (0.123/0.105), alibi (0.108/0.105), qwen4_hd (0.150/0.157) are all < 0.50 — all within ~2× of the 0.0859 chance macro, i.e., **essentially unfit**. CDQI (0.809/0.803) passes alone.

### 1.3 Evidence-gap disclosure (mandatory honesty)

The task asks for "full training loss & step-by-step trajectories." **They do not exist in the sealed artifact.** The `training` field of every record contains exactly:

```json
{"steps": 1536, "examples": 24576, "data_sha256": "...", "lr_sha256": "c1f7db21...", "last_loss": <float>, "energy": {...}}
```

`train_falsify_cdqi_1m.py::train()` accumulates the LR schedule into a list but stores only its SHA-256 digest (`lr_sha256`) and the final `loss.item()` (`last_loss`). No per-step or per-interval loss is recorded anywhere in the JSON. Curve-level diagnosis (slow convergence vs. grokking-from-plateau vs. divergence-then-recovery) is **impossible from this artifact**; the diagnosis below rests on `last_loss` + final accuracies + the exact loss functional, and I flag trajectory recording as an R2 requirement (§6).

### 1.4 Loss-functional decomposition (exact arithmetic)

`sqrt_token_ce` (`cdqi_1m_models.py`): per row, `CE_sum / sqrt(n_supervised)`, then batch `Σ rows / Σ sqrt(n)`. Each training batch = 16 rows = 4 per task, with n = 4 (recall), 8 (state), 6 (induction), 4 (overwrite).

- **Chance loss** (all tasks at uniform prediction): numerator = 4·(4·ln32/2 + 8·ln4/√8 + 6·ln32/√6 + 4·ln32/2) = 4·(6.931+3.922+8.497+6.931) = 105.12; denominator = 4·(2+2.828+2.449+2) = 37.11 → **loss_chance = 2.832**.
- **State-at-chance floor** (recall/induction/overwrite at ~0 CE, state at ln4 per label): numerator = 4·3.922 = 15.69 → **floor = 0.4228**.

Measured `last_loss`: baselines 2.74–2.83 ≈ **chance (2.832)** — they learned almost nothing, slightly below chance only via marginal/statistical shortcuts. CDQI 0.4268/0.4651 sits **exactly on the state-at-chance floor 0.4228** — the three key–value tasks are driven to ~0 CE and **zero progress was made on state** (see Q2). no_csot 0.58/0.50 is slightly above floor, consistent with its overwrite@128 of 0.961/0.898.

### 1.5 Root-cause elimination (T3)

Candidate causes from the task: (a) insufficient steps/tokens before induction-head grokking, (b) LR/optimizer/warmup/weight-decay mismatch, (c) multi-task gradient interference from `state`, (d) depth/head count.

- **(b) Eliminated as a differential cause.** All 12 records carry the identical `lr_sha256 = c1f7db21f3c69c6ad4a5a0bcffd175615d6f04a9b21ca9d8ed89f1d826c6a4ac` and per-seed identical `data_sha256` (validator-enforced). Schedule (`cdqi_1m_protocol.py::lr`): peak 0.0025, 64-step linear warmup, cosine to 10% (`0.55 + 0.45·cos(π·phase)`, phase→1 gives factor 0.10 — matches prereg "cosine decay to 10%"); AdamW betas (0.9, 0.95), wd 0.1 on ndim≥2 params else 0, grad clip 1.0, BF16 autocast, FP32 master, deterministic algorithms, TF32 off. CDQI converged under this exact schedule, so the schedule is not universally broken. *Caveat I cannot eliminate from the artifact:* baselines might need a different LR/warmup — an interaction effect, not a mismatch; no evidence for it exists either way because no curves were recorded.
- **(c) Eliminated as root cause.** All arms receive the identical 4-task mix (4 examples/task/batch, `rows()` shuffles `list(TASKS)*(BATCH//4)`). CDQI and no_csot converged on 3 of 4 tasks under the same interference; no_delay — which shares CDQI's entire stack except the delay taps — failed. Interference alone cannot explain the pattern. (State's contribution to gradient noise is unquantifiable without per-task curves — artifact gap.)
- **(d) Eliminated as differential.** All six arms: 5 pre-norm blocks, D=128, H=4, DH=32, SwiGLU FFN, 76-token vocab, 32-class head; parameters 962,990–963,616 (max spread 0.056%, validator-enforced ≤0.1%). Depth/head count is identical across arms. (Depth *is* the bedrock cause of the **state** failure — Q2 — but not of the baseline fit failure.)
- **(a) CONFIRMED as proximate cause.** Budget = 1,536 steps × 16 examples × 128 tokens = **3,145,728 tokens**, i.e., 6,144 examples per task, sequence 128. Baselines ended at chance loss (2.74–2.83 vs 2.832) with chance-level accuracy on recall/induction/overwrite at L=128 (0.03–0.13 vs 0.031 chance). RoPE/ALiBi full attention must *discover* key-matching QK circuits from random init; 3.1M tokens is far below typical induction-head grokking budgets for a 5-layer d=128 model on synthetic bindings. No grokking occurred within budget. qwen4_hd (HD recurrence in 4/5 blocks, learned decay init dt=−3 → λ≈0.95/token, half-life ≈14 tokens, no delay taps, no CSOT) got slightly below chance (2.35) but still chance-level accuracy — recurrence alone did not rescue it.

**Root cause statement:** `baseline_fit: false` is caused by a **trainability gap at the preregistered fixed budget** — the baselines' mixers lack the inductive bias that lets CDQI assemble key–value binding circuits within 1,536 steps, so they never left chance level. It is *not* an optimizer misconfiguration (identical schedule, CDQI converged), *not* multi-task interference (identical mix, CDQI converged), and *not* capacity (identical depth/width/heads). Whether baselines would eventually grok with 10–100× budget is **untested by this run** — that is precisely the R2 experiment (§6).

---

## 2. Q2 — Why did EVERY arm score 0.23–0.27 on `state`?

### 2.1 The generator, verbatim (`cdqi_1m_protocol.py::sample`)

```python
if task == "state":
    # Uniform initial state, ordered noncommuting updates (cycle and swap).
    s = rng.randrange(4)
    x[1] = 32 + s
    for i in range(2, length):
        op = rng.randrange(4)
        x[i] = 68 + op
        if op == 0:
            s = (s + 1) % 4
        elif op == 1 and s < 2:
            s = 1 - s
        elif op == 2:
            s = (s - 1) % 4
        if (i + 1) % (length // n) == 0:
            y[i] = s
    return x, y
```

`n = COUNTS["state"] = 8` checkpoints. Ops: cycle +1, **conditional** swap (only when s<2; identity when s∈{2,3}), inverse cycle −1, identity (op 3). The label at each checkpoint is a function of the **entire op prefix** — an O(L)-deep, **noncommutative, context-dependent** composition. The state marginal remains uniform under every op, so the best constant predictor scores exactly 0.25.

### 2.2 Measured: pure chance, everywhere

All 12 runs × 4 lengths: state accuracy ∈ [0.203, 0.307], and the **shuffled null is the same number** (e.g., cdqi s370 L=128: accuracy 0.234, shuffled 0.234; llama_rope s371 L=2048: 0.211 vs 0.211). Accuracy ≈ deranged-label accuracy = **zero information about the target**. The `shuffled_null` gate passes trivially for state because its threshold is 0.35 while chance itself is 0.25 (other tasks: 0.10 vs chance 0.031).

### 2.3 Proof it is architectural obstruction, not under-training or misalignment (T2/T3)

- **Not (a) misaligned/unlearnable target:** the target is deterministic and well-defined; a sufficiently deep sequential model can compute it. The task is honestly generated (G1 preflight independently recovered state labels).
- **Not (c) merely under-trained:** CDQI's `last_loss` 0.4268/0.4651 equals the computed **state-at-chance floor 0.4228** (§1.4) — CDQI drove the other three tasks to ~0 CE and made *zero* measurable progress on state. If state were slowly learning, loss would sit *below* the floor. Baselines sit at the all-chance point 2.83. No arm is on a partial-state-learning trajectory.
- **IS (b) depth / non-commutative composition obstruction:**
  - *Attention arms (llama_rope, alibi, qwen4_hd block 3):* computing s at position i requires composing up to i−2 conditional ops. Each layer provides one attention hop (a convex combination of value vectors); 5 layers ≈ ≤5 effective composition steps vs. up to 2,046 ops at L=2048 (126 ops even at L=128). Information-theoretically out of reach at any training budget for these lengths.
  - *CDQI family:* the recurrent HD state is a per-head 32×32 matrix updated by a **linear** gated delta rule with fixed decay 63/64 per token and a Frobenius cap at each 16-token chunk boundary. (63/64)^L decays with half-life ≈44 tokens; (63/64)^2048 ≈ 1.3×10⁻¹⁴ — the initial state token (position 1) is exponentially erased. A linear recurrence cannot exactly implement the *conditional* swap (branching on s<2), and the cap+decay destroy long-range composition. The convex sink mixes recurrent read with attention, but attention has the same 5-hop limit.
- **Corroving ablation evidence:** no_csot and no_delay — which retain the HD state — also score exactly 0.25 on state. Every architecture in the study fails identically, which is the signature of a task beyond all of their composition depths, not of a training bug.

**Root cause statement:** `state` at 0.23–0.27 is **pure 1/4 chance caused by an architectural composition-depth obstruction** (O(L) noncommutative conditional updates vs. 5 layers / exponentially-decaying linear state), uniformly across all six arms; it is not a data bug, not a label misalignment, and not fixable by more steps at these lengths for these architectures.

---

## 3. Q3 — Are the CDQI wins genuine and confound-free?

### 3.1 CDQI vs no_csot overwrite (and vs no_delay induction) — the ablation itself is clean

Verbatim @L=2048 (seed 370 / 371):

| comparison | cdqi | control | Δ |
|---|---:|---:|---:|
| overwrite vs no_csot | 0.980 / 0.852 | 0.160 / 0.285 | **+82.0 / +56.7 pp** |
| induction vs no_delay | 0.995 / 0.995 | 0.122 / 0.128 | +87.3 / +86.7 pp |

Dose–response across lengths (no_csot overwrite, s370): 0.961 → 0.609 → 0.305 → 0.160 at L=128/512/1024/2048, while cdqi holds 1.000 → 1.000 → 0.996 → 0.980. Same pattern seed 371 (0.898 → 0.570 → 0.453 → 0.285 vs 0.980 → 0.973 → 0.938 → 0.852).

**Confound checks on the ablation design (all pass):** identical per-seed `data_sha256` and `lr_sha256` across all 12 records (validator-enforced); controls init from the same private CPU RNG (`torch.Generator().manual_seed(seed)`) so every shared tensor is identical at init; no_csot differs *only* by deleting the `occ` parameter (4 heads × 5 layers = 20 params; 963,230 → 963,210) and its CSOT summand; no_delay differs only by deleting the delay logits (963,230 → 962,990). Parameter parity enforced (max/min−1 ≤ 0.001). The CSOT mechanism story is coherent with the code: `csot()` charges events `j < write < query` with threshold ½ and squared positive part, and `scoring()` subtracts `(4 + 60·sigmoid(occ))·kappa·occ` from the attention bias — i.e., it suppresses attention to **occluded (overwritten) keys**, which is exactly what the 3-round overwrite stress requires.

**One genuine confound found (brutal honesty):** the `no_delay` control **never converged** (last_loss 2.45/2.39 ≈ chance; induction@128 = 0.112/0.122 vs cdqi 1.000/0.995). The `mechanisms` gate ("strict induction gain over no_delay") therefore compares a converged model against an unconverged one — it passes, but it does **not** isolate "delay taps → OOD induction"; it mostly re-measures "delay taps → trainability at all." (Incidentally this is itself a finding: the delay-simplex taps are load-bearing for optimization in this family.) The no_csot comparison does not suffer this confound — no_csot converged (macro@128 0.80) — so the **overwrite/CSOT claim is clean**; the **induction/delay claim is confounded by control non-convergence**.

### 3.2 WD-CSD clustering confound audit — key-ID-free, but geometry-coupled

Verbatim clustering (`cdqi_1m_sparse.py::Index.__init__`):

```python
# Same clustering for every arm. No token, target or task metadata.
order = (k[..., 0].double() + 1e6 * (bias < -3).double()).argsort(stable=True)
self.k, self.v = [x.gather(1, order[..., None].expand_as(x)).unflatten(1, (-1, C)) for x in (k, v)]
```

with `C = 16`. **Verdict on the holosphere#31-style confound: ABSENT.** Clustering uses no token IDs, no key IDs, no positions, no task metadata — only the cached key vector's first coordinate plus a stale-bias bucket flag (`bias < -3`), all of which are legitimate decode-time cache content. The prereg declares this ("Sort by stale bias bucket and first key coordinate, group by 16").

**But two honest caveats:**
1. It is a **1-D single-coordinate sort**, not a geometry-agnostic clustering. Its pruning power depends on how each arm's key geometry projects onto `k[...,0]`. CDQI's keys are radially normalized to the unit ball (`radial(k, True)`), so `k[...,0]` ordering is meaningful; RoPE keys are position-rotated, so the same sort barely separates them. The cross-arm pruned-% comparison (below) is therefore **partly a clustering-geometry interaction, not a pure model property**. The exact verifier makes each arm's *own* pruning sound; it does not make the *cross-arm comparison* clustering-agnostic.
2. Pruned-% is measured on **one query per length** (the last overwrite key of one fresh stream, `benchmark_at`) — a single-sample statistic, not an average over queries.

**Exactness (the part that is fully sound):** `check_exact` replays every executed scaled dot product and additive bias as **exact dyadic rationals** (`Fraction` via `dyadics`) and independently verifies every upper bound, lower bound, keep mask, and dropped maximum against margin 13/2 = 6.5. Result: **violations = 0 for every arm × length × seed**; `same_argmax = true` everywhere; max logit error ≤ 6.4×10⁻⁴ (gate: ≤ 0.5).

Verbatim pruned clusters (of total; 5 layers × n/4 clusters):

| arm | L=1024 | L=2048 | L=4096 | speedup (dense/sparse median ms) |
|---|---:|---:|---:|---:|
| cdqi s370 | 988/1280 = **77.2%** | 2277/2560 = 88.9% | 4814/5120 = 94.0% | 0.503 / 0.542 / 0.508 |
| cdqi s371 | 973/1280 = **76.0%** | 2292/2560 = 89.5% | 4899/5120 = 95.7% | 0.481 / 0.479 / 0.508 |
| llama_rope s370 | 17/1280 = **1.3%** | 31/2560 = 1.2% | 251/5120 = 4.9% | 0.394 / 0.391 / 0.417 |
| llama_rope s371 | 43/1280 = **3.4%** | 97/2560 = 3.8% | 105/5120 = 2.1% | 0.386 / 0.301 / 0.383 |
| alibi s370 | 921/1280 = 71.9% | 1749/2560 = 68.3% | 3954/5120 = 77.2% | 0.264 / 0.261 / 0.275 |
| alibi s371 | 1011/1280 = 79.0% | 2066/2560 = 80.7% | 4582/5120 = 89.5% | 0.265 / 0.267 / 0.265 |
| qwen4_hd s370 | 59/256 = 23.0% | 0/512 | 0/1024 | 0.773 / 0.747 / 0.777 |
| qwen4_hd s371 | 0/256 | 0/512 | 0/1024 | 0.795 / 0.726 / 0.727 |

**Hardware-immunity framing corrected:** the pruning is exact-safe (0 violations, matching argmax) and CDQI prunes 76–96% vs llama_rope's 1.3–4.9% — genuine as an *exactness-preserving sparsity* result. But **speedup < 1 for every arm at every length (0.26–0.80): the sparse decode path is 1.3–3.8× SLOWER than dense** at these sizes. The prereg anticipated this ("Claim speedup only for ratios above 1; report slowdowns unchanged"), and the `wd` gate requires only exactness + ≥1 pruned cluster for CDQI — it passes. **No latency win was achieved or claimed; "hardware immunity" must not be read as a wall-clock result.**

### 3.3 IH-4 vs W4-H64 on CDQI (verbatim drop_pp / SQNR dB)

| mode | seed | L=128 | L=512 | L=1024 | L=2048 |
|---|---|---|---|---|---|
| W4-H64 | 370 | +0.39 / 25.3 | +0.05 / 24.7 | −0.20 / 22.7 | +1.33 / 21.3 |
| W4-H64 | 371 | −0.26 / 23.1 | +0.31 / 22.5 | −0.03 / 21.0 | −1.60 / 19.1 |
| IH-4 | 370 | −0.24 / 28.1 | −0.44 / 27.7 | **+0.78 / 25.4** | −0.15 / 26.2 |
| IH-4 | 371 | +0.05 / 24.6 | +0.59 / 24.2 | +0.55 / 23.0 | −1.07 / 21.0 |
| W4A4 | 370 | +0.44 / 22.4 | −0.15 / 22.3 | +0.03 / 21.4 | +0.83 / 19.8 |
| W4A4 | 371 | +0.54 / 20.2 | +0.60 / 19.9 | +1.06 / 18.8 | −0.54 / 18.0 |

IH-4 achieves **higher SQNR than W4-H64 at every length on both seeds** (better logit fidelity), with comparable macro drop. The `w4` gate (W4-H64 drop < 2 pp and macro > 0.98×dense at L=1024, 2048) **passes**, but the s370@L=2048 margin is thin: drop +1.33 pp (< 2) and macro 0.796 vs required 0.98×0.8092 = 0.7930 — a **0.3 pp margin**. Negative drops (quantized *better* than dense) appear repeatedly; with macro near 0.80 driven by three near-perfect tasks, small macro differences are within noise of the 64-sample eval — treat sub-pp drops as noise, not signal.

### 3.4 Remaining battery, verbatim

- **leaks:** `[0.0, 0.0, 0.0]` for all 12 records — FP64 CPU, BF16 CUDA, BF16-autocast CUDA prefix-equality oracles (cuts include 256/257 and 512/513/514). `causal` gate PASS.
- **shuffled_null:** PASS. All non-state shuffled accuracies ≤ 0.066 (gate ≤ 0.10); state shuffled ∈ [0.21, 0.31] (gate ≤ 0.35 — loose because chance = 0.25, see Q2).
- **memory:** `residual_bytes = 0` and `residual_reserved_mib = 0.0` for all 12 records; per-arm peak ≤ 834.9 MiB (gate < 5,632); reserved ≤ 4,608 MiB; `post_exit_mib = 2` (gate < 50). `resource` gate PASS.
- **ane (Q15.16 exact rational certificates):** CDQI: **0 L1 fails, 0 L2 fails, 0 uncertified, 0 stress-overflow rows** on both seeds (edge `CB64` down / `convex_heads` out; gate requires exactly this). Baselines: also 0/0 certified on their own edges, **but the injected norm-54.5·√128 post-norm stress witness overflows Q15.16 in baseline down_proj rows: llama_rope 156/243, alibi 130/304, qwen4_hd 140/90 overflow rows** (CDQI: 0). The prereg's secondary baseline-overflow prediction is **CONFIRMED** — CDQI's CB64 wire bounds are doing real work.
- **ptq:** full table in §3.3; all modes finite, complete, signal/noise recorded; `w4` gate PASS (thin margin noted).
- **run_energy (NVML, same GPU UUID):** `nvml_avg_power_w = 44.34008 W`, `seconds = 1864.095`, `energy_wh_run = 22.959478 Wh`, `tokens = 37,748,736` (= 12 × 3,145,728), `energy_j_per_tok = 0.0021896 J`, `energy_tok_per_j = 456.71`, `samples = 90,145`, `max_gap_s = 0.4636` (< 1 s), `peak_mib = 834.94`. Per-arm training energy (Wh, s370/s371): llama_rope 0.325/0.333, alibi 0.308/0.338, qwen4_hd 0.957/1.060, cdqi 1.864/2.077, no_csot 1.732/1.773, no_delay 1.754/2.559 (sum 15.08 Wh ≤ run total, eval included). **Honest telemetry caveat:** per-seed wall time varies up to 2.4× (no_delay 130.5 s vs 314.3 s; cdqi 122.9 s vs 215.0 s) with lower average power on seed 371 (34.78 W vs 54.61 W) — laptop-GPU clock/thermal drift; cross-seed energy comparisons are noisy, though all sampling gates passed.

### 3.5 Genuineness verdict

| Claim | Verdict |
|---|---|
| CDQI absolute OOD accuracy (recall/induction ~99–100%, overwrite 98%/85% @16×) | **Genuine** — clean single-arm result, exact eval replay, both seeds |
| overwrite win vs no_csot (+82/+56 pp @2048) | **Genuine, confound-free** — clean ablation, converged control, dose–response across L, both seeds |
| induction win vs no_delay | **Confounded** — no_delay never converged; gate passes but isolates trainability, not the delay mechanism |
| WD-CSD 77.2%/76.0% pruned, 0 violations | **Genuine exactness result; key-ID-free (holosphere#31 confound absent); but 1-D sort couples pruned-% to key geometry and n=1 query per length** |
| WD-CSD as speedup | **NOT achieved** — all speedups < 1 (sparse 1.3–3.8× slower); no latency claim permissible |
| IH-4 < 0.78 pp @ 25.4 dB | **Genuine** (s370@1024); IH-4 ≥ W4-H64 SQNR everywhere |
| ANE 0/0 fails + 0 stress overflows (CDQI) vs 90–304 baseline stress overflows | **Genuine**, exact rational arithmetic |
| advantage gate (≥10 pp over best baseline @8×/16×) | **Passes but confounded** — baselines at chance; measures trainability gap, not equal-fit architecture gap |

---

## 4. Q4 — SOP-27 Recursive Why-Peel (T1–T4 per layer)

**Layer 0 — Observation (T1 Trace):** KILL; 8/9 gates pass; `baseline_fit` false. CDQI: recall/induction/overwrite 98–100% at 1×→16×; baselines 3–17% (chance) at all lengths; state 20–31% (chance) for all six arms at all lengths.

**Layer 1 — Why did the run KILL?** (T2) `baseline_fit` requires every primary arm macro@128 ≥ 0.50; llama_rope/alibi/qwen4_hd scored 0.105–0.157. (T3) Not an integrity failure: all hashes, seals, telemetry, causality, exactness checks passed; the validator itself computed and confirmed the gate vector. (T4) Bedrock: the preregistered comparison floor (converged baselines) did not exist at the frozen budget.

**Layer 2 — Why are baselines at chance at L=128?** (T1) last_loss 2.74–2.83 vs computed chance 2.832; per-task accuracies ≈ 1/32. (T2) 1,536 steps × 16 × 128 = 3.15M tokens; attention mixers must discover binding circuits from init; none did. (T3) Eliminated: optimizer mismatch (identical LR/data hashes; CDQI converged), multi-task interference (identical mix; CDQI converged), capacity (identical depth/width/heads, ≤0.056% param spread). (T4) Bedrock: **inductive-bias mismatch between mixer and task causal structure at fixed small budget** — CDQI's capped pre-write HD state + delay-simplex taps + radial unit-ball q/k + CSOT scoring assemble key–value binding almost immediately (last_loss 0.43 = state floor), while RoPE/ALiBi/HD-hybrid do not within 1,536 steps. Whether baselines grok eventually is untested.

**Layer 3 — Why did CDQI solve recall/induction/overwrite OOD while baselines stayed at chance?** (T1) cdqi recall 1.000 at all L both seeds; induction 0.995–1.000; overwrite 0.852–1.000; baselines flat at chance from L=128 to L=2048 (no degradation *because never fitted*). (T2) Mechanism per ablations: delay taps necessary for convergence (no_delay unconverged); CSOT necessary for overwrite retention OOD (no_csot 0.160 vs 0.980 @2048) but not for in-distribution fit (no_csot macro@128 0.80); HD state alone insufficient (qwen4_hd unconverged). Length extrapolation is structural: CSOT's `kappa = log(e+pos+1)/log(e+128)` and the recurrent read don't depend on absolute position the way RoPE phases do, and the binding circuit is content-addressed, not position-addressed. (T3) Eliminated: eval leakage (identical draws across arms, validator replays labels from protocol; shuffled nulls at chance), seed luck (both seeds agree), parameter count (parity enforced). (T4) Bedrock: **content-addressed write/read with explicit occlusion prior matches the task's causal graph; position-based attention must re-learn it per length and didn't learn it at all within budget.** But the comparative claim remains confounded at equal-fit (Layer 1 bedrock propagates up).

**Layer 4 — Why did CDQI fail state (25%)?** (T1) All arms 0.20–0.31 = shuffled null; cdqi last_loss = state-at-chance floor 0.4228 exactly. (T2) Generator requires O(L)-deep noncommutative *conditional* composition; attention arms have 5 hops; CDQI's linear delta-rule state decays (63/64)^L (half-life ≈44 tokens; ~10⁻¹⁴ at L=2048) and is chunk-capped; a linear recurrence cannot express the conditional swap. (T3) Eliminated: misalignment (deterministic target, G1-verified), under-training (loss exactly at floor = zero progress, not partial), implementation bug (all six independent architectures fail identically). (T4) Bedrock: **state tracking at these lengths is outside the composition depth of every architecture in the study** — a task-design mismatch for a 5-layer 1M-param comparison, and the prereg's loose 0.35 null threshold for state implicitly acknowledges chance = 0.25.

**Layer 5 — Why did the prereg produce a KILL rather than an informative PASS/FAIL on the primary question?** (T1) Decision rule: "A PASS requires every condition on each seed. A valid failed hypothesis is KILL." (T2) `baseline_fit` is a *precondition* gate bundled into the same all-must-pass vector as the primary extrapolation gates. (T3) Not a validator bug — the gate vector is exactly what the prereg specifies. (T4) Bedrock: **the protocol conflates "baselines trainable at budget" with "CDQI architecturally superior"** — one KILL vector cannot distinguish "hypothesis falsified" from "comparison floor missing." R2 must separate precondition gates from primary gates.

---

## 5. What is actually established (Law-4 honest summary)

1. **Established:** CDQI (this exact 963,230-param configuration, this data, this budget) achieves 98–100% on recall/induction/overwrite at up to 16× length OOD, both seeds, with exact causality, exact ANE certificates (0/0/0), exact-verified WD-CSD pruning (76–96% pruned, 0 violations), and W4-H64 within gate. These are genuine single-arm results.
2. **Established:** the CSOT occlusion term is necessary for overwrite OOD retention (clean converged ablation, dose–response, both seeds).
3. **Established:** all six architectures are at pure chance on `state` — architectural composition-depth obstruction, not a training defect.
4. **NOT established:** any architectural superiority claim *at equal fit*. The baselines never fitted L=128 (chance-level loss), so `advantage` and `mechanisms` gate passes compare converged vs unconverged models. The delay-tap induction claim is additionally confounded by no_delay's own non-convergence.
5. **NOT established:** any WD-CSD wall-clock speedup (all ratios < 1) — and the cross-arm pruned-% comparison is coupled to the 1-D `k[...,0]` sort geometry.
6. **Protocol verdict:** KILL is correct and honest per the preregistered decision rule; the run is valid evidence that *the preregistered hypothesis package* (which bundled baseline fit as a precondition) failed — primarily on the trainability precondition, not on CDQI's absolute capabilities.

---

## 6. R2 minimal experiment protocol (`CDQI 1M R2` fair-baseline)

1. **Converge the baselines before any OOD comparison.** Keep every frozen element (data stream hashes, LR schedule shape, seeds 370/371, eval protocol) but scale the training budget for the three baselines until each reaches **≥0.90 macro@L=128** (state excluded from the fit criterion or thresholded at chance-aware levels, since §2 proves it unreachable for all arms). Report the grokking curve (loss vs. steps) to find the budget where RoPE/ALiBi/HD-hybrid actually fit; only then re-run the ≥10 pp @8×/16× advantage gate. This converts the comparison from trainability to architecture.
2. **Record full loss trajectories.** Log per-step (or per-64-step) total and per-task loss for every arm in R2. The R1 artifact's `last_loss`-only recording made curve-level diagnosis impossible (§1.3) — this is the single largest evidence gap.
3. **Key-ID-free PCA WD-CSD re-run.** Replace the `k[...,0] + 1e6·(bias<−3)` sort with clustering on PCA (or random-projection) of the **full key vectors** — still zero token/task metadata — keeping the exact dyadic verifier unchanged. Averages over ≥32 decode queries per length, not one. Success criterion: CDQI's pruned-% and 0-violations survive clustering change; if pruned-% collapses, the R1 number was a coordinate-sort artifact. Also report per-arm pruned-% under *both* clusterings to de-confound the cross-arm comparison.
4. **Repair or replace the no_delay control.** Either budget no_delay to convergence (it currently sits at chance loss 2.45) or restate the mechanisms gate as a converged-control comparison; otherwise the induction/delay attribution remains unisolated.
5. **State-task diagnosis (cheap, CPU-only possible):** (a) train any arm on `state` at L=128 with 10–100× steps to test whether *any* progress is possible in-distribution; (b) run a commutative ablation (cycle-only ops, no conditional swap) to separate noncommutativity from depth as the obstruction; (c) consider dropping `state` from the macro or reporting it separately, since it is chance for every architecture and currently dilutes macro by a constant 0.25/4.
6. **Separate precondition gates from primary gates** in the R2 prereg so a baseline-fit failure cannot mask the primary extrapolation verdict (and vice versa).
7. **Telemetry:** pin GPU clocks (or record them) to remove the up-to-2.4× cross-seed wall-time drift observed in R1 before making any energy-per-token comparisons across seeds.

---

## 7. Analyst limitations (stated, not hand-waved)

- No step-by-step loss curves exist in the sealed artifact; all trajectory-level language above is inference from `last_loss` + final accuracies + the exact loss functional, and is labeled as such.
- The "baselines would grok with more budget" hypothesis is untested; R1 cannot distinguish "never" from "not within 1,536 steps."
- WD-CSD pruned-% is a single-query statistic per length; cross-arm comparisons are clustering-geometry-coupled (1-D sort).
- Sub-percentage-point PTQ macro differences are within 64-sample eval noise; only the SQNR ordering (IH-4 > W4-H64 everywhere) is treated as solid.
- I did not re-execute any training or GPU measurement; all numbers are verbatim extractions from the sealed JSON and source files listed in §0.

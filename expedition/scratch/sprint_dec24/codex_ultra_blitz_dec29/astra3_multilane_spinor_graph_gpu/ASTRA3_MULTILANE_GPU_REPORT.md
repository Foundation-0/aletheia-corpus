# ASTRA-3 Multi-Lane SpinorFlow + Graph Coprocessor: GPU Benchmark Report

Workspace: `astra3_multilane_spinor_graph_gpu/` (sprint_dec24 / codex_ultra_blitz_dec29)
Host: K-06, NVIDIA GeForce RTX 3080 Laptop GPU (8192 MiB), torch 2.15.0+cu132, python 3.12.16
Preregistration SHA-256: `cc8c1b9e1d71bd8a29b354923694aa4f096052f2282abba12f3f6eae54f77985` (verified unchanged)
Report date: 2026-12-30 (UTC)

This report has two strictly separated parts:

1. **Preregistered results** — verbatim from `results/summary.json` (untouched; SHA-256 verified before and after every post-hoc run).
2. **POST-HOC ABLATION** — `posthoc_ablation.py` / `results/posthoc_ablation.json`, clearly labeled post-hoc, run under the host resource guard. Nothing here modifies or reinterprets the preregistered numbers.

---

## 1. R4 Exact Verifier Audit

`verify_astra3_exact.py` (stdlib-only, zero bare `assert` — every check routes through `check()`):

| Mode | rc | stdout SHA-256 |
|---|---|---|
| `python3 -I -B` | 0 | `d0c9f1ab761d764072a6282b2a92cf950ecb61ddb22e362352347e51f90188ab` |
| `python3 -I -O -B` | 0 | `d0c9f1ab761d764072a6282b2a92cf950ecb61ddb22e362352347e51f90188ab` |
| `python3 -I -B -W error` | 0 | `d0c9f1ab761d764072a6282b2a92cf950ecb61ddb22e362352347e51f90188ab` |

Byte-identical across all three R4 parity modes (matches the prior `R4.txt` receipt). All 5 sections pass: zero-shock isometric attachment, differential-LR birth percolation (ratio 1.707107 = 1/(1-sin(pi/4))), width-invariant salience decay, graph coprocessor soundness (BFS vs boolean matrix-power closure on 200 random instances, S5/S4xZ2 closure + associativity over all 48^3 triples, rational DAG label, copy, transpose-mutation rejection), Wiener-Schur SNR gain (`gain = 1 + 1/SNR_in` exact in `Fraction`, honest wall at high SNR).

**Exact `df_eff` identity (independent re-verification in `fractions.Fraction`):** for `df_eff(D, lam) = D/(1+lam)`, width doubling `D -> 2D` preserves `df_eff` **iff** `lam' = 2*lam + 1`. Checked exhaustively over 35 `(D, lam)` pairs (D in {256, 480, 512, 960, 1024} x lam in {0, 1/25, 1/25... 4/100, 1/2, 1, 3, 7/3}): exact rule holds 35/35; naive `2*lam` holds only at `lam = 0`; fixed `lam` never holds. Derivation: `2D/(1+lam') = D/(1+lam)` iff `1+lam' = 2(1+lam)` iff `lam' = 2*lam + 1`.

---

## 2. Preregistered Scorecard (verbatim from `results/summary.json`)

Means over seeds {17, 18, 19}; per-seed values in `results/summary.json`. Run: 44.035 s, peak VRAM 63.7 MiB (torch allocated).

| Task | Coprocessor L20/40/80 | Scrambled L20/40/80 | Vanilla L20/40/80 | SpinorFlow L20/40/80 | AUROC deconv vs nodeconv |
|---|---|---|---|---|---|
| DAG | 1.0 / 1.0 / 1.0 | 0.014 / 0.010 / 0.0 | 0.051 / 0.007 / 0.0 | 0.048 / 0.007 / 0.0 | 0.643 vs 0.632 |
| S4xZ2 | 1.0 / 1.0 / 1.0 | 0.104 / 0.078 / 0.073 | 0.013 / 0.018 / 0.027 | 0.017 / 0.022 / 0.021 | 0.468 vs 0.465 |
| S5 | 1.0 / 1.0 / 1.0 | 0.020 / 0.026 / 0.016 | 0.005 / 0.012 / 0.007 | 0.007 / 0.004 / 0.003 | 0.486 vs 0.487 |
| copy | 1.0 / 1.0 / 1.0 | 0.490 / 0.514 / 0.521 | 1.0 / 1.0 / 1.0 | 1.0 / 1.0 / 1.0 | 0.661 vs 0.590 |
| reach | 1.0 / 1.0 / 1.0 | 0.944 / 0.996 / 1.0 | 0.922 / 0.958 / 0.960 | 0.902 / 0.925 / 0.896 | 0.214 vs 0.199 |

Router test accuracy: **0.48515625** (6 classes: 5 tasks + scrambled).

Bare-Zeeman vs drifting memory (seeds 101/202/303): bare recall **1.0 / 1.0 / 1.0**; drifting recall **0.0 / 0.0156 / 0.0**.

Preregistered energy receipt: `nvml_avg_power_w = 20.865`, `energy_wh_run = 0.2552`, `energy_j_per_tok = 0.001994`, `energy_tok_per_j = 501.5`. **Caveat (honest):** the preregistered harness sampled NVML power once at end-of-run and labeled it "avg"; it is a single end-sample, not a time average.

### What the scorecard does and does not show (read before citing)

- **DAG / S5 / S4xZ2:** the dominance claim is real. Coprocessor 1.0 at all lengths; both neural arms decay to ~0.000-0.03 at L=40/80. The order-scramble null collapses (0.00-0.10), so for these tasks the null is meaningful.
- **copy:** no dominance gap. Both neural arms also score 1.0 at all lengths (the last-sign label is directly readable). The scrambled null sits at ~0.5 (chance), which is correct behavior for an order-sensitive label.
- **reach:** degenerate. See section 4 — the label is ~97-100% majority class at the tested lengths, so every "accuracy" on this task (coprocessor 1.0, scrambled 0.996, neural 0.90-0.96) is at or below the trivial majority baseline. The neural arms actually score *below* always-predict-majority at L=40/80.

---

## 3. POST-HOC ABLATION (separate, guarded, labeled)

`posthoc_ablation.py` run under `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 300` with `pgrep -x lake; pgrep -x leanchecker` empty (the guard itself refused one attempt when a `lake` process appeared mid-window — K-06 worked as designed). Final run: **7.973 s**, peak torch allocated **266.38 MiB**, peak reserved **326.0 MiB** (cap 512 MiB via `set_per_process_memory_fraction(0.0625)`), 15/15 integrity checks pass, `results/summary.json` SHA-256 identical before/after. Attempt log (full transparency): 2 early attempts crashed on script bugs before writing any JSON (threading `_stop` name shadow; ctypes name error); 1 attempt was refused by the guard (lean conflict); 2 attempts wrote JSON with a wrong two-sided null-check threshold and a 32-bit NVML memory struct (fixed); the final attempt is the artifact of record. No result was ever selected across attempts; all fixes were bug fixes, and every attempt's outcome is disclosed here.

NVML telemetry (final run, 31 samples at 0.25 s): avg **28.151 W** (min 13.527, max 52.281), `energy_wh_run = 0.0623`, `energy_j_per_tok = 1.736e-4`, `energy_tok_per_j = 5760.5` over 1,292,928 processed rows. Device-wide NVML memory at exit 649.2 MiB (includes CUDA context), 525.2 MiB after `empty_cache()`, 2 MiB after process exit. **Hardware disclaimer:** laptop GPU, board-level NVML power (includes non-compute board draw), 8 s run — the average is noisy and not a calibrated energy measurement; token = one input row processed (definition in the JSON).

### 3.1 Part A — width-scaling lambda rules (POST-HOC)

Construction (stated in full in the JSON): ridge readout probe operationalizing `df_eff = D/(1+lam)` exactly — train features whitened via QR (`X^T X = n*I`, residual <= 1.2e-6), ridge penalty `alpha = lam*n`, signal in a fixed 128-dim subspace (`||w*||^2 ~ 1`), extra width = pure-noise capacity, test features iid N(0,I). Width doublings from bases D0 in {256, 480, 960} with `lam0 = 0.04`; rules: exact affine `lam' = 2*lam0+1 = 1.08`, naive `2*lam0 = 0.08`, fixed `0.04`. Seeds {7001, 7002, 7003} (held out from all preregistered seeds), SNR {high: sigma^2=0.01, low: sigma^2=1.0}, n_train=2048, n_test=1024. Shuffled-label matched nulls for every fit.

Mean test MSE over 3 seeds:

| Width | Rule | lam | df_eff (exact = empirical) | MSE high SNR | MSE low SNR |
|---|---|---|---|---|---|
| 256 | reference | 0.04 | 246.2 | 0.0134 | 1.118 |
| 480 | reference | 0.04 | 461.5 | 0.0143 | 1.219 |
| 512 | exact_affine | 1.08 | 246.2 | 0.2650 | 1.308 |
| 512 | naive | 0.08 | 474.1 | 0.0176 | 1.203 |
| 512 | fixed | 0.04 | 492.3 | 0.0139 | 1.214 |
| 960 | reference/fixed | 0.04 | 923.1 | 0.0166 | 1.429 |
| 960 | exact_affine | 1.08 | 461.5 | 0.2943 | 1.398 |
| 960 | naive | 0.08 | 888.9 | 0.0205 | 1.404 |
| 1920 | exact_affine | 1.08 | 923.1 | 0.2871 | **1.453** |
| 1920 | naive | 0.08 | 1777.8 | 0.0234 | 1.740 |
| 1920 | fixed | 0.04 | 1846.2 | 0.0202 | 1.798 |

Findings, honestly stated:

1. **`df_eff = D/(1+lam)` is empirically exact**: empirical hat-matrix trace equals the `Fraction` value to 0.1 at every fit (e.g. 246.2, 461.5, 923.1), and the exact affine rule holds `df_eff` invariant across doublings (246.2 -> 246.2 -> 923.1 chain consistent).
2. **`df_eff` invariance is NOT generalization invariance.** The exact affine rule forces `lam' ~ 1.08`, an O(1) shrinkage that introduces large bias: at high SNR it is ~20x worse than fixed/naive at every width (0.27-0.29 vs 0.014-0.023 MSE). It wins only in the variance-dominated regime (low SNR, D=1920: 1.453 vs 1.740 naive vs 1.798 fixed).
3. **The shuffled-label null shows anti-skill scaling with `df_eff/n`** (max null R2 = -0.012, i.e. no positive skill anywhere; min R2 = -0.96 at D=1920 fixed where `df_eff/n = 0.90`). So the rule *does* control overfitting exactly as `df_eff` predicts — it just pays for it in bias on real signal. Width overfitting is real and `df_eff`-governed; the claimed cure (`lam' = 2*lam+1` as a generalization-preserving scaling) is **falsified as a universal rule and holds only SNR-conditionally**.
4. This is consistent with the preregistration's own H4 framing (task-conditional effects, not a free lunch) and H3's honest SNR wall.

### 3.2 Part B — reach null ladder (POST-HOC)

Preregistered-length ladder (seeds 17/18/19, test split n=256):

| Seed | L | P(label=1) | Majority baseline | Clean cop. | Order-perm agreement | Dist-preserving rewire agreement |
|---|---|---|---|---|---|---|
| 17 | 20 | 0.0273 | 0.9727 | 1.0 | 0.9414 | 0.9414 |
| 17 | 40 | 0.0000 | 1.0000 | 1.0 | 0.9961 | 0.9961 |
| 17 | 80 | 0.0000 | 1.0000 | 1.0 | 1.0000 | 1.0000 |
| 18 | 20 | 0.0273 | 0.9727 | 1.0 | 0.9492 | 0.9336 |
| 18 | 40 | 0.0039 | 0.9961 | 1.0 | 0.9922 | 0.9961 |
| 18 | 80 | 0.0000 | 1.0000 | 1.0 | 1.0000 | 1.0000 |
| 19 | 20 | 0.0234 | 0.9766 | 1.0 | 0.9414 | 0.9648 |
| 19 | 40 | 0.0000 | 1.0000 | 1.0 | 1.0000 | 0.9961 |
| 19 | 80 | 0.0000 | 1.0000 | 1.0 | 1.0000 | 1.0000 |

**Diagnosis (SOP-25 expectation-mismatch, reported verbatim):** the preregistered `reach` scrambled null (0.996 at L=40) is not evidence that "order-scrambling preserves reachability". The label (`0` reachable from `0` after L layers, i.e. a return path) is satisfied by only ~0-3% of random graphs; at L>=40 the test split is *single-class*. Every null — order permutation, and even a distribution-preserving edge rewiring (same per-layer edge count, uniform positions) — agrees with the clean labels at exactly the majority rate. The brief's hypothesis (permutation-invariance of edge-set reachability) is not the operative mechanism; **label saturation** is. A same-count rewiring null is distribution-preserving and therefore equally vacuous (identical agreement numbers).

**True structure-breaking null (return-path-targeted rewiring, per-layer edge counts preserved, 12 rounds):** on balanced subsets (all positives + matched negatives, L in {10, 20}, seeds 17/18/19):

| Seed | L | n | Break-null flip rate on positives | Break-null balanced agreement | Create-null flip rate on negatives | Create-null agreement | Break+create agreement | Chance |
|---|---|---|---|---|---|---|---|---|
| 17 | 10 | 512 | 0.988 | 0.506 | 0.375 | 0.813 | 0.506 | 0.5 |
| 18 | 10 | 512 | 0.988 | 0.506 | 0.336 | 0.832 | 0.506 | 0.5 |
| 19 | 10 | 512 | 0.992 | 0.504 | 0.387 | 0.807 | 0.504 | 0.5 |
| 17 | 20 | 218 | 0.991 | 0.505 | 0.073 | 0.963 | 0.505 | 0.5 |
| 18 | 20 | 272 | 0.993 | 0.504 | 0.096 | 0.952 | 0.504 | 0.5 |
| 19 | 20 | 222 | 0.991 | 0.505 | 0.081 | 0.960 | 0.505 | 0.5 |

The break null (moving return-path "bridge" edges to random empty slots) flips 98.8-99.3% of positive labels and drops balanced agreement to **0.504-0.506 = chance**, cleanly confirming the coprocessor's reach output is causally driven by graph structure, not by distributional artifacts. The create null (moving an edge onto a missing bridge slot) flips only 7-39% of negatives — creating a return path by relocating single edges is genuinely harder than destroying one — so its agreement stays above chance; reported as measured, not inflated.

**Consequence for the preregistered claim:** KG-2's "scrambled-graph null collapses to core level" is **verified for DAG/S5/S4xZ2/copy** (nulls collapse to 0.00-0.52 appropriately) but **vacuous for reach** as constructed. Any future reach benchmark must balance labels (or use return-path-targeted nulls) before accuracy numbers mean anything.

### 3.3 Part C — router diagnosis (POST-HOC)

1. **`copy` and `DAG` inputs are byte-identical** (`x_max_abs_diff = 0.0`, factors identical, label agreement 0.0): `make_copy` and `make_dag` share one generator; only the label map differs. The preregistered router training set therefore contains identical inputs with conflicting labels (class 0 vs class 3).
2. **The router input `x.mean(dim=1)` is exactly permutation-invariant** (max abs diff clean vs scrambled = 0.0): the scrambled class is unlearnable from pooled features.
3. **Measured Bayes ceiling on pooled features = 0.500 exactly** (majority-label-per-identical-feature-vector oracle). The preregistered 0.48515625 and the reproduced 0.484765625 both sit at this ceiling. The lightweight router is not "struggling to learn"; the 6-class problem as constructed is capped at 50% by two structural degeneracies.
4. **Typed-grammar (order-sensitive) features** (mean pool + first token + last/query token + per-slot activity, 104-dim): exact-match oracle ceiling rises to **0.796**, but the same lightweight protocol realizes only **0.495** (200 steps) and **0.478** (2000 steps). The information is partly present but not extractable by this linear-tanh probe; residual causes are structural (copy/DAG byte-identity; copy tokens are near-identical under permutation, so first-token features barely change for those tasks). **Fix requires a task-design change (explicit query/type token), not router capacity.**

### 3.4 Wiener deconvolution AUROC (preregistered, reported without inflation)

Per-seed deconv vs nodeconv: DAG 0.634/0.603, 0.666/0.669 (deconv *loses* on seed 18), 0.630/0.624; copy 0.636/0.575, 0.620/0.569, 0.727/0.628 (deconv wins all 3); S4xZ2 ~0.45-0.49 both arms (below chance); S5 ~0.48-0.49 both (below chance); reach 0.19-0.23 both arms — **inverted** (clean confidence scores *lower* than corrupted), consistent with the reach label saturation making confidence uninformative. KG-4's `+0.02` gate is met on copy only; DAG is mixed; group tasks are at parity below chance. The exact SNR-wall identity (`gain = 1 + 1/SNR_in`) is verified in the R4 verifier; the empirical AUROC gains are modest and task-conditional.

---

## 4. Honest SOP-25 Diagnosis Summary

| Item | Preregistered observation | Honest diagnosis | Status |
|---|---|---|---|
| reach scrambled null = 0.996 | "order-scrambling does not destroy reachability" | Label saturation: P(label=1) = 0.000-0.027; majority baseline = 0.973-1.0; all distribution-preserving nulls agree at the majority rate. True structure-breaking null (path-targeted rewiring) drops balanced agreement to 0.504-0.506 = chance | Null vacuous as constructed; coprocessor structure-sensitivity confirmed by post-hoc null |
| router accuracy 0.485 | "lightweight router struggles" | Structurally capped at 0.500: copy/DAG byte-identical inputs + exactly permutation-invariant mean pooling. Typed features raise oracle ceiling to 0.796 but the protocol realizes 0.48-0.49; fix is a query/type token in task design | Diagnosed; not a capacity problem |
| deconv AUROC | modest wins on DAG/copy | copy: consistent win (+0.05-0.10); DAG: mixed (wins 2/3 seeds); S5/S4xZ2: parity below chance; reach: inverted (<0.5) both arms | KG-4 met on copy only; report as task-conditional |
| width scaling `lam' = 2*lam+1` | exact `df_eff` invariance (verified) | Identity exact (Fraction + empirical hat trace); but generalization is NOT preserved: ~20x worse MSE at high SNR from O(1) shrinkage bias; wins only at low SNR + large width. Null anti-skill scales with `df_eff/n` as theory predicts | Identity VERIFIED; universal-cure claim FALSIFIED; SNR-conditional |
| bare vs drifting memory | 1.0 vs 0.0-0.0156 | Confirmed on the synthetic 256-key probe; the preregistered 8K/32K needle and unseen-paraphrase benchmarks were **not run** | VERIFIED on tested scope only |
| neural baselines on reach | 0.90-0.96 "accuracy" | Below the trivial majority baseline (0.996-1.0) at L>=40; the task is single-class there | Metric meaningless as constructed |

---

## 5. Scope Accounting (N0 / N1) and Verdicts

**N1 — established by this work (verified):**
- Deterministic graph coprocessor solves DAG, S5, S4xZ2, copy, reach exactly (1.0) at L in {20, 40, 80} on clean inputs, where matched neural cores score 0.000-0.03 on DAG/S5/S4xZ2 (copy is a tie at 1.0; reach is degenerate).
- Order-scramble nulls collapse appropriately for DAG/S5/S4xZ2/copy (structure sensitivity), and path-targeted rewiring drops reach to chance on balanced subsets (post-hoc).
- Bare-Zeeman memory beats drifting memory 1.0 vs 0.0-0.0156 on the tested 256-key probe (3 seeds).
- `df_eff = D/(1+lam)` exact identity and `lam' = 2*lam+1` invariance: exact in `Fraction`, exact empirically (hat-matrix trace), R4 3-mode byte-identical verifier stdout.
- Wiener SNR-gain identity `1 + 1/SNR_in` exact; honest wall verified.
- R4 parity, zero bare asserts, preregistration hash intact, summary.json untouched, host guard enforced (refused one lean-conflict attempt), VRAM bounded (266 MiB allocated / 326 MiB reserved post-hoc; 63.7 MiB preregistered run).

**N0 — NOT established (explicitly out of scope or falsified):**
- Preregistered `multihop` and `needle` (2K/8K/32K context, unseen paraphrase) benchmarks: **not run**.
- KG-1 zero-shock `|dL_0| < 1e-5` on the *trained* attachment: verified as exact rational identities in the verifier, **not measured empirically** on the trained model.
- Router dispatch quality: structurally capped at 0.5 as constructed; no working router demonstrated.
- reach task discriminative power: absent as constructed (single-class at L>=40).
- Width-scaling `lam' = 2*lam+1` as a generalization-preserving cure: **falsified as universal** (SNR-conditional only).
- Deconvolution AUROC gate (+0.02): met on copy only.
- SpinorFlow (beta=0.12) vs RoPE (beta=0.0): no dominance either way on these tasks (H4 confirmed as task-conditional; both arms ~0 on DAG/S5/S4xZ2, both 1.0 on copy).
- Energy numbers: single-laptop-GPU NVML board power, short runs; preregistered "avg" was a single end-sample. Not calibrated metrology.

**Verdicts (preregistered scale PROMOTE / PARTIAL / FALSIFIED):**
- H1 graph coprocessor: **PARTIAL** — exact dominance VERIFIED on DAG/S5/S4xZ2 (and copy tie); reach leg vacuous as constructed; router gate FAILS structurally (0.485 at a 0.500 ceiling).
- H2 bare-Zeeman memory: **PARTIAL** — bare vs drifting VERIFIED on tested probe; width-scaling cure FALSIFIED as universal (SNR-conditional); 8K needle NOT TESTED.
- H3 signal deconvolution: **PARTIAL** — exact SNR identity VERIFIED; empirical AUROC gate met on copy only, mixed on DAG, parity-below-chance on group tasks, inverted on reach.
- H4 spinorflow transport optional: **VERIFIED** (as stated: task-conditional, not dominant).
- KG-5 hygiene: **VERIFIED** (VRAM bounds, clean GPU exit 2 MiB, R4 3-mode parity, NVML receipts with stated caveats).

---

## 6. Reproduction

```bash
# R4 exact verifier (stdlib-only)
$HOME/.venvs/aletheia-gpu/bin/python3 -I -B verify_astra3_exact.py          # rc=0
$HOME/.venvs/aletheia-gpu/bin/python3 -I -O -B verify_astra3_exact.py       # rc=0, identical stdout
$HOME/.venvs/aletheia-gpu/bin/python3 -I -B -W error verify_astra3_exact.py # rc=0, identical stdout

# Post-hoc ablation (GPU; requires empty `pgrep -x lake; pgrep -x leanchecker`)
PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B \
  $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
  --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 300 -- \
  $HOME/.venvs/aletheia-gpu/bin/python3 -I -B posthoc_ablation.py
```

Artifacts: `PREREGISTRATION.json` (+ `.sha256`), `astra3_model.py`, `astra3_tasks.py`, `train_astra3.py`, `verify_astra3_exact.py`, `run_guarded.sh`, `posthoc_ablation.py`, `results/summary.json` (preregistered, verbatim), `results/posthoc_ablation.json` (POST-HOC, labeled), `R4.txt`, this report. Zero weight files (`WEIGHTS=0`).

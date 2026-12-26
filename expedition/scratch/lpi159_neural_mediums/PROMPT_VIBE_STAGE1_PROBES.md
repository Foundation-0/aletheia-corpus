# LPI-159 Stage-1 Controlled Empirical Prototype & Benchmark

## Objective
Build and run a clean, fast, parameter-matched PyTorch + exact-Q Stage-1 benchmark testing whether our three newly proved mathematical structures actually beat standard Euclidean neural mediums out-of-distribution (OOD) on data, numbers, and logic — AND empirically verify our negative controls / proved kills.

## Environment & Engineering Constraints
- Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES=""` (fast deterministic CPU run, total runtime strictly <= 60 seconds).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/probe_lpi159_mediums.py`.
- ZERO bare `assert` statements anywhere in the script (use explicit `if not cond: raise RuntimeError(...)`).
- Verify `3x R4` parity: run with `-I -B`, `-I -O -B`, and `-I -B -W error` (all must exit 0 with identical metrics/verdicts).
- Save full structured JSON output to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/STAGE1_MEDIUMS_VERDICT.json`.
- Write a crisp <=30-line summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/SUMMARY_VIBE_STAGE1.md`.

## Three Controlled Experiments (ALL parameter-matched, >=3 seeds, OOD splits, explicit ablations)

### Experiment 1 — Data Medium: Schur-Green Second-Pivot Layer vs Softmax & Linear Attention
1. **Task 1A (Correlated/Redundant Context OOD Invariance):**
   - Synthetic associative retrieval / linear-Gaussian field conditioning: observe `m` context keys/values `(K_i, y_i)` drawn from a latent vector `Y` (`y_i = k_i^T Y + eps`), where training has unique keys, and OOD evaluation duplicates a distractor key `r` times (`r in {1, 2, 4, 8, 16}`).
   - Compare **Schur-Green Conditioning Layer** (`Q_T` via exact Woodbury `(K^T K + lambda I)^{-1} K^T y` with learned feature map `phi` and learned damping `lambda > 0`) vs **Standard Softmax Attention** vs **Unwhitened Linear Attention** (matched parameter counts!).
   - Measure OOD MSE degradation ratio from `r=1` to `r=16`.
2. **Task 1B (Global Contradiction Detection via Bessel Slack `s_T = H - Q_T`):**
   - Present 4-tap observation sets (inspired by our `K_4` global compatibility witness): half are globally consistent with a single latent state `Y` (`||Y||^2 <= H`), half are locally pairwise-consistent (every pair looks valid) yet globally inconsistent (`Q_T > H`, negative Bessel slack `s_T < 0`).
   - Compare **Bordered-Bessel Slack Detector** vs **Matched-Param Pairwise Attention/MLP Classifier** on OOD scale/dimension shifts. Report AUROC & accuracy across 3 seeds.

### Experiment 2 — Number Medium: Adelic Haar-Ultrametric Residue-Tower Medium vs Euclidean Baselines
1. **Task 2A (OOD Magnitude Generalization on Exact Arithmetic & Carry Depth):**
   - Train ONLY on small integers `a, b in [1, 2000]`.
   - Test strictly OOD on **10x-500x larger unseen integers** `a, b in [10_000, 1_000_000]`!
   - Tasks:
     (i) Exact prime-power carry depth `v_3(a + b)` (clipped to `{0,1,2,3+}`),
     (ii) Exact modular multiplication `(a * b) mod 36` (36 = 2^2 * 3^2 composite modulus),
     (iii) Coprimality / shared prime factor detection `gcd(a, b, 30) > 1`.
   - Compare **4 matched-parameter models** (log exact parameter counts for each!):
     1. `AdelicHaarTower`: prime-power residue-tower encoding `(n mod p^k)` for `p in {2,3,5}` with Haar-ultrametric tree weights + `log(1+|n|)` channel.
     2. `ValuationOnlyAblation` (NEGATIVE CONTROL / PROVED KILL): only `v_p(n)` depths + `log(1+|n|)` (NO residue classes — must FAIL on `v_3(a+b)` carries per our proved `1+1=2` vs `1+2=3` obstruction!).
     3. `EuclideanSinusoidalMLP`: standard scalar/log + multi-frequency Fourier/sinusoidal features + MLP.
     4. `BinaryBitsMLP`: standard 20-bit binary representation + MLP (note: bits > 11 are unseen during training in `[1, 2000]`!).
   - Report OOD accuracy across 3 seeds for all 4 models on all 3 tasks!

### Experiment 3 — Logic Medium: Krein Directed-Entailment + Primal-Dual Strassen vs Symmetric Euclidean
1. **Task 3A (OOD Transitive Depth, Strict Asymmetry, & Contradiction/Cycle Detection):**
   - Generate directed implication DAGs + negated/contradictory clauses (e.g., partial orders / Horn chains). Train ONLY on edge distances `d <= 2` (`A -> B` and `A -> B -> C`).
   - Test OOD on:
     (i) Deep transitive chains `d in {3, 4, 5, 6}` (forward `A -> ... -> Z`),
     (ii) Reversed pairs `(Z, A)` (strict asymmetry — must output False!),
     (iii) Contradiction detection (cycles containing negation `A -> ... -> not A`).
   - Compare **3 matched-parameter models**:
     1. `KreinStrassenMedium`: symmetric SPD metric part + skew-symmetric directed operator `J` (Regime-III Krein bilinear form + monotone Strassen witness gap `Delta = phi(B) - phi(A) >= 0`).
     2. `SymmetricEuclidean`: standard cosine/dot-product + MLP readout.
     3. `UnconstrainedBilinear`: general unconstrained `u^T W v` (no monotone witness or skew structure).
2. **Task 3B (Exact-Q Tripod Wall Verification):**
   - Directly verify numerically & via exact `fractions.Fraction` that for the unit tripod (`K_{1,3}`), the grounded-Green Gram `G = I_3` embeds with distortion `1.000000` (exact), whereas squared-distance Euclidean embedding (`C_o = 2I_3 - 11^T`) has det `-4`, minimum eigenvalue `-1`, and provable metric distortion floor `>= 3/2` (squared ratio `9/4` vs optimal Euclidean Gram projection).

## Honesty Requirement
Report raw numbers honestly — including any task where the new medium ties or loses to a baseline, or where a negative control behaves unexpectedly. Do not tune test-set hyperparameters.

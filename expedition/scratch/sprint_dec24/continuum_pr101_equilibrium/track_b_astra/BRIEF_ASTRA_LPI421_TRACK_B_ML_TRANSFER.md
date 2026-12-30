# Task: `LPI-421` Track B — Exact-Operator ML/Inference Transfer + Independent Stability Cross-Check (`codex gpt-6.3-astra`, CPU-Only Stage 1)

## Strict Host Guard & Discipline
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`).** Another live RTX 3080 run (`LPI-420` Blueprint E) currently holds the GPU (`heavy=held`). **DO NOT touch CUDA/GPU, DO NOT run `lake`/`lean`, DO NOT load multi-GB LLM weights in RAM (`< 2 GiB` RAM ceiling).**
- **ZERO shared code with Track A** when running independent verification checks!
- Keep `PYTHONDONTWRITEBYTECODE=1` (`python3 -I -B`), zero `__pycache__`, `WEIGHTS=0` in `expedition/`, R4 3/3 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on every script you write.
- Write all scripts, logs, JSON receipts, and reports strictly inside:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/track_b_astra/`

## Primary Inputs (Read Verbatim First)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/track_a_opus56/OPUS56_LPI421_TRACK_A_REPORT.md` (especially Part 1 §1.5, Part 3 Why-Peel, and Part 4 Bare-Operator Table!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/PR101_T0_EXCAVATION_AND_INTERPOSE.md` (Track B framing & existing pillar anchors)

## Core Mission (Law 5 Exact-Operator Transfer — ZERO Vocabulary Smuggling!)
Take the **exact proved bare mathematical operators** from Track A (NOT PR `#101`'s unverified physics!) and execute three sharp, falsifiable, CPU-verified Stage-1 strikes + Stage-2 GPU promotion designs:

### Strike 0 (Independent Cross-Family Audit of Track A's Flat-Space Instability Discovery — Zero Shared Code!)
Before we ever cite Track A's dramatic finding publicly, independently re-derive and verify (from scratch in your own Python/SymPy/Fraction script `indep_check_bianconi_instability.py`, WITHOUT copying `verify_pr101_math.py`) Section 1.5 of `OPUS56_LPI421_TRACK_A_REPORT.md`:
- Linearize both (a) the repaired $4\times 4$ model $F(g) = -\operatorname{Tr}\ln(I - \beta \operatorname{Ric} g^{-1})$ and (b) Bianconi's three-block vacuum action (`R ⊕ Ric ⊕ Riem`) around Minkowski / flat space in harmonic/de Donder (and gauge-invariant SVT / Barnes–Rivers spin-projector) decomposition!
- Check explicitly:
  1. Are the two extra modes' squared masses genuinely of **opposite sign** for BOTH signs of $\beta \neq 0$ (meaning flat space is ALWAYS linearly unstable / tachyonic or ghost-tachyonic), OR is one mode a pure gauge artifact, OR does a specific relative weighting of the 3 blocks (`R`, `Ric`, `Riem`, e.g. Gauss–Bonnet combination) cancel the instability?
  2. State an explicit `# VERDICT_S0: CONFIRMED_INSTABILITY | GAUGE_ARTIFACT | SUBTLETY_FOUND` with exact rational/symbolic coefficients!

### Strike M1 — Discrete Mori–Zwanzig Memory ($\Pi U^{t+1} = \sum_{s=0}^{t} \Pi U (QU)^s \Pi U^{t-s} + \Pi U (QU)^t Q$) & Resolution-Pythagoras ($D(\mu\|\Pi_2\mu) = D(\mu\|\Pi_1\mu) + D(\Pi_1\mu\|\Pi_2\mu)$) for Quantized / Compressed / Observer-Point Inference
1. **Exact Formulation:** When an inference stack projects or quantizes an internal state $x_t$ through finite resolution $\Pi$ (e.g. `SphereMap`/KV-cache/activation quantization or observer-point measurement $y_t = H x_t + \eta_t$ from `LPI-411`/`LPI-412`), discarding the orthogonal sub-resolution component $Q = I - \Pi$ at every layer/step turns deterministic hidden dynamics into apparent noise. By Track A's exact identity, the exact error decomposes into:
   - A **deterministic non-Markovian memory kernel** $\sum_{s=0}^{t} \Pi U (QU)^s \Pi U^{t-s}$ (recoverable purely from past **resolved/quantized** states without ever storing full-precision $Q$!), plus
   - An **initial sub-resolution residual** $\Pi U (QU)^t Q$.
2. **CPU Stage-1 Experiment (`exp_m1_mori_zwanzig_quant.py`):**
   - Build a clean, deterministic, multi-seed CPU benchmark across BOTH:
     (a) Linear & mildly nonlinear multi-layer residual/recurrent operators $U$ under structured finite-resolution projection $\Pi$ (low-rank, block-average, and uniform/LUT4 quantizer with matched orthogonal `H64` pre-rotation vs raw unrotated!), AND
     (b) Finite-state Markov / deterministic-permutation coarse-graining checking exact tightness of Track A's Pinsker commutator bound $\|(\pi\Phi - \Phi_{\mathrm{macro}}\pi)\mu\|_1 \le \sqrt{2 D(\mu\|\Pi\mu)}$ AND nested-resolution Bregman–Pythagoras $D(\mu\|\Pi_2\mu) = D(\mu\|\Pi_1\mu) + D(\Pi_1\mu\|\Pi_2\mu)$.
   - Compare **head-to-head on held-out out-of-sample trajectories** (equal stored state budget!):
     1. Baseline naive drop-$Q$ quantized/projected rollout (`Markov-0`),
     2. Blind i.i.d. noise whitening / scalar gain recalibration (`Naive-Gain`),
     3. **Mori–Zwanzig 1-step & $k$-step resolved-history memory correction** (`MZ-1`, `MZ-2` — using ONLY past resolved states $\Pi x_{t-1}, \Pi x_{t-2}$!),
     4. **`H64`/orthogonal rotation + `MZ-1` braided arm** (`Rot+MZ-1`),
     5. **Matched shuffled-kernel / scrambled-history null** (`MZ-Null`).
   - **Preregistered Kill Gate:** `MZ-1` (and/or `Rot+MZ-1`) MUST strictly beat BOTH naive drop-$Q$, scalar recalibration, AND `MZ-Null` on out-of-sample multi-step MSE / KL across held-out seeds (report exact paired ratios, bootstrap 95% CI, and Holm-corrected p-values); explicitly measure the exact crossover regime where $Q U$ mixing is fast (memory short, `MZ-1` big win) vs slow/chaotic (memory long, `MZ-1` ceiling)!

### Strike M2 — GENERIC / Metriplectic Architecture Theorem ($\dot{x} = L\nabla E + M\nabla S$, $L^\top = -L, M \succeq 0, L\nabla S = 0 = M\nabla E$) vs Pure Equilibrium Relaxation
1. **Exact Formulation:** Track A proved that purely symmetric relaxation $M \nabla S$ ($M \succeq 0$) has real spectrum and **zero periodic orbits** (cannot perform reversible state tracking, phase transport, or non-Abelian group composition!), whereas a GENERIC / metriplectic system separates **conservative reversible transport ($L\nabla E$, skew)** from **equilibrium damping ($M\nabla S$, PSD)** with degeneracy $L\nabla S = 0, M\nabla E = 0$ so energy is conserved while entropy/Lyapunov potential decreases monotonically!
2. **CPU Stage-1 Experiment (`exp_m2_generic_metriplectic_layer.py`):**
   - Construct exact parameter-matched & FLOP-matched discrete recurrent / depth-unrolled layers on CPU (using Cayley / Crank–Nicolson symplectic integrator for $L$ so $\|x\|$ / energy stays exact!):
     1. `Pure-M` (symmetric PSD equilibrium relaxation only — gradient/LayerNorm-like attractor),
     2. `Pure-L` (pure skew/orthogonal reversible transport only — no damping/contraction),
     3. `Unconstrained-LM` (arbitrary $A = L + M$ without degeneracy $L\nabla S = 0, M\nabla E = 0$),
     4. **`GENERIC-Exact`** ($L\nabla E + M\nabla S$ enforcing exact structural degeneracy $L\nabla S = 0, M\nabla E = 0$ — separating conservative phase/memory manifold from dissipative error-contraction subspace!),
     5. `Null-Shuffle` (matched random skew/PSD perturbation).
   - Benchmark on two clean algorithmic + dynamical CPU suites with **OOD length extrapolation** ($L_{\text{train}} \to 4\times, 8\times L_{\text{train}}$) and **noise-injection / shock recovery**:
     - Task A: Noisy multi-frequency phase/group state tracking (requires BOTH reversible memory transport AND rapid off-manifold noise contraction!),
     - Task B: Perturbed attractor + periodic-orbit discrimination (tests exact Track A obstruction: `Pure-M` must fail periodic orbit tracking, `Pure-L` must fail off-manifold noise rejection, while `GENERIC-Exact` should cleanly separate the two!).
   - **Preregistered Kill Gate:** Quantify honestly where `GENERIC-Exact` beats `Unconstrained-LM`, `Pure-M`, and `Pure-L` (OOD length stability + perturbation recovery + exact invariant drift) AND report honestly if `Unconstrained-LM` matches or beats `GENERIC-Exact` on clean in-distribution loss!

### Strike M3 — Concrete GPU Stage-2 Blueprint & Matrix-Log Regularizer Stability Guardrail
1. Using the exact results of Strikes 0, M1, and M2 (promoting ONLY what genuinely survives Stage-1 CPU kill gates!), design ONE concrete, minimal, high-leverage **RTX 3080 Stage-2 experiment** on a real local open-weight LLM (`Qwen2.5-1.5B-Instruct` or `LFM3-1.7B` — e.g., **Zero-Extra-KV Mori–Zwanzig 1-Step Deconvolution on Quantized KV-Cache / Residual Stream** braided with `SphereMap H64`, OR **GENERIC Degeneracy Check on `SpinorFlow`/`Weft`**, whichever shows the sharpest proved advantage in M1/M2!).
2. State the exact **Matrix-Log / Quantum-Relative-Entropy Loss Guardrail** derived from Track A's Culver/cone proof (`diag(-1,-2)` vs `-I_2`, `det > 0` insufficient; linear instability when indefinite/indefinite-curvature enters $\operatorname{Tr}\ln(I+X)$) so future ML losses never hit silent NaN/instability cliffs.

## Mandatory Verification Before Finishing
- Run ALL created Python scripts under full **R4 3/3 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) confirming byte-identical JSON outputs and zero bare `assert`s, zero `__pycache__`, `WEIGHTS=0`.
- Save `SHA256SUMS` inside `track_b_astra/`.

## Required Deliverable
Write your comprehensive, strictly factual report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/track_b_astra/ASTRA_LPI421_TRACK_B_REPORT.md`
Start line 1 with `# VERDICT: TRACK_B_STAGE1_COMPLETE` (or `# VERDICT: BLOCKED`), followed on line 2 by exact sub-verdicts:
`S0: <...> | M1: <PROMOTE_TO_STAGE2 | PARTIAL | KILLED_STAGE1> | M2: <PROMOTE_TO_STAGE2 | PARTIAL | KILLED_STAGE1>`
Include exact numerical tables, bootstrap CIs, Holm p-values, honest kill/failure reporting (Law 4), R4 3/3 receipts + SHA-256s, and the concrete Stage-2 RTX 3080 follow-up spec (if M1 or M2 earns promotion).

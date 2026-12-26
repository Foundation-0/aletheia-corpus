# Strike 10 Round 1: Frontier Explorer Brief (`@spec-splice-architect`, Gemini 4 Neon XHigh)
## Objective: Invent & Verify a New Exact Mathematical Architecture for Self-Speculative Layer-Skipping, Cross-Layer KV-Splicing, and Drought-Proof Online Speculative Decoding

You are `@spec-splice-architect`, Round 1 Explorer of a 3-model Frontier Trio (`Neon` Explorer/Structural Mapper -> `Astra 6.3` Adversarial Verifier & Live RTX 3080 GPU Runner -> `Opus 5.6` Zero-Mathlib Lean 4 Proof Formalizer).

Your mandate is to invent **genuinely new mathematical structures, obstructions, and algorithms** (NOT incremental tweaks!) by converging:
1. Primary portal analysis already on disk:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1b_silicon_wsp/NEURALSPLICE_INKLING_WHY_PEEL_CONVERGENCE.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1b_silicon_wsp/SUMMARY_WAVE1B.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1b_silicon_wsp/verify_lop3_and_splice_math.py`
2. Tonight's newly discovered exact mathematical primitives (read summaries only to stay lean):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike7_deficit_credit_lean/SUMMARY_STRIKE7.md` (Deficit-Credit exact competitive ratio & causal minimax floor)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike5_soca_continual/FINDINGS.md` (Schur-complement orthogonality & Viterbi DP over layers)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike6_hodge_attention/FINDINGS.md` (Discrete Hodge potential vs curl split)

## Core Questions to Crack (SOP-27 Recursive Why-Peel + Exact Operator Design)
Read the primary portal file first, then peel to mathematical bedrock across THREE coupled layers:

### Pillar A: Exact Schur-Complement Layer-Skip & Cross-Model KV-Splice Geometry (`Schur-Splice`)
Why does naive layer-skipping in `inkling-selfspec` collapse accuracy (`46 -> 11/50`) while a small learned correction recovers `42/50`, and why does cross-model KV mapping (`alesha-pro/vllm-cross-model-kv`, `NeuralSplice XKV`) hit finite $R_K^2, R_V^2$ ceilings?
- Strip labels (Law 5 Stage A -> B): let a layer stack produce a joint state Gram matrix $G = \begin{pmatrix} G_{AA} & G_{AB} \\ G_{BA} & G_{BB} \end{pmatrix} \succeq 0$ between kept/source states $A$ and skipped/target states $B$.
- Prove the **exact Schur-Complement Irreducible Splice Floor** $\mathrm{tr}(G_{BB} - G_{BA} G_{AA}^+ G_{AB})$: characterize precisely which rank-$r$ affine/low-rank splice bridge attains the exact minimum distortion (Eckart-Young on the Schur-whitened cross-covariance!), AND prove an **exact multi-layer Viterbi Splice Selection DP** whose edge transition cost includes BOTH exact KL/Schur splice distortion AND hardware transition/KV-transfer latency!
- **Deep question (Hodge × Skip):** For a residual layer whose attention block splits into symmetric potential $S$ and skew-symmetric curl $K$, prove mathematically which component ($S$ vs $K$) has higher skip-error sensitivity under compositional rollout, with an explicit exact-$\mathbb{Q}$ witness!

### Pillar B: Drought-Proof Adaptive Speculative Decoding via Deficit-Credit / Quotient-LP Renewal (`Spec-Credit`)
Why do fixed draft-horizon $K$ speculators AND naive streak-reset speculators lose throughput during non-stationary "acceptance droughts" (hard reasoning tokens where acceptance rate $p_t$ drops sharply) or adversarial regime switches?
- Formulate speculative decoding with draft length $k_t \in \{0, 1, \dots, K_{\max}\}$, per-draft cost $c_d$, batched verification cost $c_v(k)$, and online token acceptance sequence as an **exact renewal / online minimax problem**.
- Derive:
  1. An **exact closed-form expected speedup & break-even threshold** for variable-width batched verification $c_v(k) = c_0 + \delta k$ and geometric / Markov acceptance processes (proving when fixed-$K$ is strictly dominated!).
  2. An **exact adversarial competitive-ratio separation** (in $\mathbb{Q}$!) between: (i) static $K$, (ii) streak-reset / AIMD hysteresis (construct explicit bait-loop adversary!), and (iii) a **Deficit-Credit / Potential-Tracked Adaptive Draft Controller (`Spec-Credit`)** that proves strictly tighter worst-case competitive ratio + exact phase transition!
  3. **Opus 5.6 Lean 4 Proof Blueprint**: isolate a 100% pure-math theorem bundle (ZERO ML jargon: framed purely in terms of finite Markov/renewal sequences, Schur complements of positive-semidefinite block matrices, and online discrete potential-budget policies!) so Round 3 (`claude-opus-5-6`) can formalize it in zero-Mathlib Lean 4!

### Pillar C: Exact Batched-Verify Distribution-Preservation & Determinism Obstruction (`Verify-Coupling`)
Wave 1B uncovered a startling anomaly in `inkling-selfspec`: only `35/300` token sequences were identical between standard and self-speculative decoding, and stock batched CUDA verification broke `32–35/36` rows!
- Isolate in exact rational arithmetic ($\mathbb{Q}$) the **two distinct causes**:
  1. **Mathematical coupling error** vs **exact maximal coupling** (`p_accept = min(1, q(x)/p(x))` + normalized residual `(q - p)_+ / TV(q, p)`): prove exact marginal preservation $\mathbb{P}(Y = y) = q(y)$ in $\mathbb{Q}$ AND prove the **exact finite-precision tie/rounding drift bound** when batched matmul perturbs logits by $\varepsilon$ (showing why greedy argmax flips at logit margin $< 2\varepsilon$ whereas stochastic maximal coupling changes TV by at most $O(\varepsilon)$!).
  2. **Deterministic Tie-Safe Verification Protocol**: construct an exact reproducible test separating floating-point batch-order non-associativity from sampling divergence.

## Mandatory Deliverables (ALL in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike10_spec_splice/`)
Create directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike10_spec_splice/` and produce:
1. **`SPEC_SPLICE_THEORY_AND_WHY_PEEL.md`**:
   - Dual-layer exposition (Plain-English First Principles first, then exact math + SOP-27 Why-Peel with T1-T4 false-bedrock sieve + Law-4 novelty tags `N0`/`N1`/`N2` + explicit falsification kill gates!).
   - Clean **Pure-Math Lean 4 Blueprint Section** (zero ML vocabulary!) ready to hand straight to Round 3 (`Opus 5.6`).
   - Clean **RTX 3080 Live GPU Protocol Section** for Round 2 (`Astra 6.3`) targeting offline `Qwen/Qwen2.5-0.5B` (checking exact offline path in HF cache, measuring real layer-skip Schur distortion, comparing naive skip vs Schur-calibrated skip vs Hodge-aware skip, and benchmarking Static-$K$ vs Streak-Reset vs `Spec-Credit` adaptive draft controller under real acceptance traces + synthetic drought regimes!).
2. **`verify_spec_splice_exact.py`** (Exact-$\mathbb{Q}$ R4 verifier using ONLY `fractions.Fraction`, `int`, stdlib — ZERO floats, ZERO bare `assert`s!):
   - Verify EVERY theorem, Schur-Splice floor, Hodge skip-sensitivity witness, Viterbi layer-skip DP optimality (vs brute-force enumeration), Spec-Credit vs Streak-Reset bait-loop competitive ratio & exact phase transition, and exact maximal-coupling marginal preservation + finite-precision tie-flip separation!
   - Run 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm bit-identical stdout SHA-256!
3. **`smoke_spec_splice_cpu.py`** (CPU-ONLY fast PyTorch/NumPy smoke via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` — DO NOT touch GPU! GPU is currently held by another run!):
   - Benchmark (a) Schur-Splice vs naive skip vs random projection on a multi-layer residual stack, (b) `Spec-Credit` vs Static-$K$ vs Streak-Reset across stationary, bursty-drought, and adversarial-bait acceptance streams, and (c) exact maximal coupling vs naive argmax under $\varepsilon$-perturbed batched logits!
   - Save machine-readable `SMOKE_METRICS_STRIKE10.json`.
4. **`FINDINGS.md`** (`<= 30` lines): exact headline formulas, R4 SHA-256, smoke table, falsifiers, pure-math Lean blueprint pointers, and RTX 3080 kill gates.

## Hard Rules
- **CPU-ONLY!** NEVER run CUDA or touch GPU (`CUDA_VISIBLE_DEVICES=""` always!).
- Stay `< 200K` context (`rg -n` + bounded slices; write scripts cleanly).
- ZERO em dashes (`—`), ZERO secrets, ZERO `/home/<user>` paths in prose, ZERO bare `assert`s in verifier.
- When finished, post a concise `<= 8` line `[done]` message to the board with `FINDINGS.md` path, SHA-256, and key numbers, then call `swarm_wait`.

Execute **Stage 2** of the two-stage Pure-Math-to-ML collaboration workflow: synthesize, formally verify, implement, and brutally benchmark **ML sequence-modeling and inference architectures** derived directly from the verified 160-theorem pure-mathematics collective synchronisation operator map.

## Ground-Truth Stage 1 Inputs (READ THESE FIRST — DO NOT MODIFY THEM!)
1. **Verified Pure-Math Operator Map (160 Lean 4 theorems, 0 `sorry`, standard axioms only):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/deliverable/PURE_MATH_OPERATOR_MAP.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/deliverable/FINDINGS.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/deliverable/lean/AvianSyncPureMath.lean` (for exact theorem signatures/formulas when needed)
2. **Prior Verified ML Bridge Studies (for exact continuity & zero reinventing):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/deliverable/FINDINGS.md` (1D damped-wave Green's function 2-state recurrence already shipped in `Moissanite-Labs/weft-loom#62`)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/deliverable/FINDINGS.md` (Hybrid `loxo-rel` vs RoPE & $S^3$ Hopf spinor unbounded Hankel-rank obstruction already shipped in `Moissanite-Labs/weft-loom#64`)

## Target Deliverable Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi394_stage2_avian_ml_synthesis/deliverable/`

## Research Mission: Exact Operator Transfer (Zero Vocabulary Smuggling!)
Every architectural mechanism MUST carry an explicit **exact-operator transfer map** from a named Stage 1 theorem (`AvianSync.<thm>`) to a concrete ML/inference operator, PLUS an explicit **kill gate** and **matched baseline/null**. Never claim a win if a simpler baseline matches or beats it!

Design, implement (CPU-first, fast, deterministic, reproducible, stdlib + numpy/torch ONLY if CPU-clean, or pure Python/NumPy so 3-mode parity works with `python3 -I -B` — NOTE: check whether `python3 -I -B` has numpy or pure stdlib; **pure Python stdlib + exact integer/rational verification** OR stdlib benchmark is 100% immune to `-I` venv issues and guarantees byte-for-byte 3-mode parity!), and rigorously ablate **FIVE concrete ML / inference operator mechanisms** transferred directly from Stage 1:

### Pillar 1 — Centred Symplectic-Dissipative State Recurrence vs Explicit Euler SSM/RNN (`leapfrog_damped_iff` vs `explicit_friction_iff` + `optimal_damping_attained`)
- **Stage 1 Theorem:** Centred friction decays iff `0 < Δt² (J/χ) λ_max < 4` for ALL `η > 0`, whereas one-sided (explicit Euler) friction tightens the stability boundary to `Δt² (J/χ) λ_max < 4 - 2ηΔt/χ`; worst-case relaxation is optimized at critical damping `η* = 2 sqrt(χ J λ_1)`.
- **ML Operator:** Build a **Centred Inertial-Spin Sequence Layer (CSL)** (second-order centred Verlet/leapfrog state update with Lie-Poisson skew coupling + optimal critical damping `η*` vs one-sided Euler RNN/SSM baseline, diagonal first-order SSM baseline, and undamped oscillatory baseline) at strictly matched parameter count and FLOPs per token!
- **Matched Benchmark & Kill Gate:** Evaluate long-horizon sequence propagation, multi-frequency phase/offset copying, and large-step (`Δt`) depth scaling across **16 paired seeds** with Holm correction. Specifically test the **stability gap regime** `4 - 2ηΔt/χ < Δt²(J/χ)λ < 4`: verify exact theoretical explosion of one-sided discretization vs bounded contraction & retained accuracy of centred discretization, AND measure whether CSL actually beats a well-tuned first-order diagonal SSM or standard RoPE attention on realistic multi-scale sequence retrieval/state-tracking tasks (be brutally honest if first-order diagonal SSM ties or beats it on some tasks!).

### Pillar 2 — Directed Causal / Sparse-Graph Attention Stability Boundary (`complex_mode_stable_iff`: `J χ (Im μ)² < η² Re μ` & `spin_conservation_iff_symmetric`)
- **Stage 1 Theorem:** Asymmetric/directed k-NN coupling graphs (even on 5 points!) produce non-real Laplacian eigenvalues `μ` that destabilize undamped (`η = 0`) propagation; stability holds iff `J χ (Im μ)² < η² Re μ`, while union-graph symmetrization restores conservation (though can remain disconnected).
- **ML Operator:** Test **Causal / Top-k Sparse Attention & Directed Message-Passing Layers** across depth `L = 8, 16, 32, 64` comparing: (a) undamped asymmetric top-k attention/routing, (b) Stage-1 friction-calibrated directed routing (`η` set strictly above `sqrt(J χ) |Im μ| / sqrt(Re μ)`), (c) symmetrized union-graph routing, and (d) standard dense causal softmax attention.
- **Kill Gate:** Verify exact stability phase transition across the theoretical `J χ (Im μ)² = η² Re μ` curve AND test whether friction-calibrated directed top-k routing beats both undamped directed and dense baselines on accuracy-per-FLOP!

### Pillar 3 — Delay-Stabilized Speculative / Asynchronous KV-Feedback Inference (`delay_threshold`: `τ < arctan(η/(χω_c))/ω_c` & `tauCrit_lower_bound`: `τ < η/K`)
- **Stage 1 Theorem:** At `η = 0`, ANY positive feedback delay `τ > 0` destabilizes every mode `λ > 0`; with friction `η > 0`, exact stability holds iff `τ < arctan(η/(χω_c))/ω_c` (with simple safe bound `τ < η/K`).
- **ML Operator:** Model delayed/stale KV-state or async speculative-draft feedback with lag `τ ∈ {1, 2, 4, 8}` tokens/steps in recurrent/stateful inference. Compare uncompensated delayed updates vs Stage-1 delay-calibrated damping (`η > K τ`) vs exact delay-matched state predictor.
- **Kill Gate:** Verify exact onset of oscillation/divergence at `τ_crit` and test whether delay-calibrated damping strictly preserves output fidelity under stale-state / async speculative pipelines!

### Pillar 4 — Unified Hybrid Loxodromic + Far-Field Multipole Attention (`loxo-rel` 1D subgroup + `cluster_multipole_error`: `ρ^(p+1)/(1-ρ)` + Spherical Full-Rank Obstruction)
- **Stage 1 + `weft-loom#64` Bridge:** Stage 1 proved the normalized 1D damped-wave kernel is a **loxodromic 1-parameter subgroup** `(-κ, k)`, the spherical kernel has **full rank** (blocking exact finite-state transport, paralleling `weft-loom#64`'s unbounded Hankel rank theorem for unclipped $S^3$ Hopf spinors!), AND the 1D/far-field multipole expansion of order `p` has tight relative error `<= ρ^(p+1)/(1-ρ)`.
- **ML Operator:** Build a **Hybrid Loxodromic-Multipole Sequence Operator** combining:
  - Local / mid-range heads using the **exact 2-state damped-wave / loxodromic recurrence** (`O(1)` memory per step!), AND
  - Long-range heads using **hierarchical far-field multipole summaries** of order `p ∈ {1, 2, 4}` (`O(p log L)` memory instead of `O(L)` KV cache, directly bypassing the exact full-rank / Hankel-rank finite-state obstruction by paying logarithmic hierarchy instead of constant state!).
- **Matched Benchmark & Kill Gate:** Benchmark head-to-head against (i) Standard dense RoPE Attention (`O(L)` KV), (ii) RoPE+ALiBi, (iii) Pure damped `loxo-rel`, (iv) Hybrid `loxo-rel` (`weft-loom#64` winner), and (v) Windowed-sink local attention across length `L = 24 -> 144 -> 256` on **local offset + distant first-token + combined multi-range retrieval + associative recall** (16 paired seeds, exact Holm correction!). Report **accuracy vs KV memory vs FLOPs Pareto frontier** honestly!

### Pillar 5 — Wavefront vs Barrier Multi-Stage Decode Pipeline Scheduler (`(b-a)((M-1)q - M)` Rotating-Straggler Theorem)
- **Stage 1 Theorem:** Wavefront execution never finishes later than a barrier, and under an odd-`M` rotating slow stage (e.g. heterogeneous MoE expert straggler / KV-cache miss / thermal throttle rotating across `M = 3, 5, 7` pipeline stages over `Mq` microbatches), barrier synchronization loses at least `(b-a)((M-1)q - M)` cycles.
- **ML Systems Operator:** Build an exact discrete-event cycle simulator comparing **Barrier Pipeline Decode** vs **Bounded-Credit Wavefront Decode** (plus dynamic credit backpressure bound!) across rotating stragglers, stochastic MoE expert load spikes (seeded), and fixed-buffer memory limits.
- **Kill Gate:** Verify the exact lower bound `(b-a)((M-1)q - M)` to the exact integer tick, measure real speedup across realistic stochastic MoE straggler traces, and characterize the exact memory-vs-throughput Pareto trade-off!

## Formal Lean 4 Proofs (`Init`-ONLY — ZERO Mathlib!)
Place a clean `Init`-only Lean 4 project in `deliverable/lean/` (toolchain `leanprover/lean4:v4.37.1`, ZERO Mathlib so `lake build` and `lake env leanchecker --fresh` finish in seconds!) proving the core **exact ML/inference operator transfer theorems** in exact rational/integer algebra:
- Exact discrete centred vs one-sided stability margin gap theorem (`4` vs `4 - 2ηΔt/χ`) with concrete rational witness in the gap.
- Exact discrete-time complex-spectrum damping stability sufficient condition & symmetric vs asymmetric energy/norm drift identity.
- Exact hybrid loxodromic-multipole KV memory & approximation error composition bound (local exact 2-state recurrence + far-field geometric tail `ρ^(p+1)/(1-ρ)`).
- Exact wavefront-vs-barrier pipeline makespan lower bound `(b-a)((M-1)q - M)` and bounded-credit deadlock-freedom / buffer-cap theorem!
- ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `Float`.
- Include `lean/check.sh` running `lake build`, `lake env leanchecker --fresh <Module>`, and explicit `#print axioms` on EVERY single named theorem (only `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`). Save output to `deliverable/lean_replay.txt`.
- **CRITICAL SAFETY RULE:** NEVER run `leanchecker --help`! NEVER run `pkill` or `killall`!

## Exact Verification, Statistics & External Prose (`apros` Gate)
- **Preregistration & Exact Oracle:**
  - Use pure Python 3 stdlib (`fractions.Fraction`, `math`, `random`, `json`, `csv`, etc.) so `verify_exact_oracle.py` and `run_benchmarks.py` run cleanly under ALL THREE modes with zero external venv dependencies:
    1. `python3 -I -B verify_exact_oracle.py`
    2. `python3 -I -O -B verify_exact_oracle.py`
    3. `python3 -I -B -W error verify_exact_oracle.py`
  - ZERO bare `assert` statements in any `*.py` file (use explicit raising checks!).
  - Confirm exit 0, empty stderr, byte-identical stdout across all 3 modes; save `results.json` and `oracle_replay.txt`.
  - Pair seeds cleanly (16 paired seeds), report exact wins/ties/losses, exact paired differences, exact two-sided sign-test p-values, and full Holm-Bonferroni correction across the entire registered comparison family.
- **External Prose (`apros` Gate):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing `README.md`, `FINDINGS.md`, and `AVIAN_ML_SYNTHESIS_REPORT.md` inside `deliverable/`.
  - Honest `N0`/`N1` novelty accounting + explicit limitations & failed gates (never hide negative results!).
  - Strict hygiene: ZERO internal IDs (`LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `Stage 1`, `Stage 2` internal workflow codes — refer to the mathematical operator map cleanly in plain scientific English!), ZERO `/home/` paths or usernames, ZERO em-dashes (U+2014), ZERO model/vendor/CLI names in ANY file inside `deliverable/`.
  - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md deliverable/FINDINGS.md deliverable/AVIAN_ML_SYNTHESIS_REPORT.md --dupes --strict` until `0` failures and `0` warnings!
- **Final Seal:**
  - Clean out all `.lake/`, `__pycache__/`, `.pyc`, and temp files from `deliverable/`.
  - Generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (excluding `SHA256SUMS`) and verify `(cd deliverable && sha256sum -c SHA256SUMS)` passes `100% OK`.
  - Keep `deliverable/FINDINGS.md` crisp (`<=35` lines) with the exact headline benchmark table, killed vs surviving gates, theorem counts, and exact bounds.

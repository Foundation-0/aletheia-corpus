# Task: Opus 5.6 Wave 23 — Pure Mathematics Frontier Referee, Gap Closure & Lean 4.37.1 Formalization

You are a frontier pure mathematician and formal verification specialist. This task is strictly **pure discrete geometry, algebraic coding theory, and Lean 4.37.1 (`Init`-only) formalization** (zero machine learning, zero neural networks, zero systems benchmarks).

## Primary T^0 Sources to Read in Full (READ-ONLY!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/CLOUD17_OPEN_ERDOS_OUT.md`
   - Candidate sharp asymptotic for spanning line-all-even sets in $\mathbb{R}^d$: $m_d = (8 + o(1))d$.
   - Candidate lower bound for all-even sets in $\mathbb{R}^d$: $n > d^{7/6}/128$.
   - Uncompiled Lean 4.37.1 certificate source embedded inside the report.
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS_V22_PURE_MATH_UNIFICATION.md`
   - Unified rate law, exact cofactor logical wall `d <= 24` for two-block `w=8` CSS lifts, refutation of the false `w=6` wall at `50` (cofactor ceiling `~87.1`), invariant-factor proof for Lucas return grids $g_n = \gcd(U_n, U_{n-1}-1)$, and the affine-plane unification lemma.
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/CLOUD37_ULTRA_QLDPC_EXACT_SPECS.md`
   - Exact algebraic specs for 13 rectangular pair-partition lift CSS codes (`w=6` at `58.78`, `w=8` at `145.52`).

## Three High-Impact Deliverables (Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v23_pure_math/`)
**Environment Constraints:** `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`. Lean 4.37.1 ONLY (`import Init`, ZERO Mathlib, ZERO `sorry`, ZERO custom `axiom`, verify via `lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>`).

### Part A — Adversarial Frontier Referee & Formalization of `CLOUD17` Discrete Geometry (`m_d = (8+o(1))d` & `n > d^{7/6}/128`)
1. Audit EVERY step of both candidate proofs in `CLOUD17_OPEN_ERDOS_OUT.md` with hostile referee standards:
   - Check every inequality, parity count, projection, incidence bound, constant, edge case, and hidden quantifier.
   - If a gap or flaw exists, exhibit the exact minimal counterexample or repair the proof rigorously (Steelman Before Falsifying, Law 2).
   - Check whether the `d^{7/6}` exponent can be tightened (e.g., via polynomial method, incidence geometry, or sharper linear-algebraic rank bounds) and whether the 3D exact minimum or nonexistence of all-even sets in $\mathbb{R}^3$ admits an exact finite obstruction certificate.
2. Extract and compile the Lean 4.37.1 certificate from `CLOUD17_OPEN_ERDOS_OUT.md` (repairing any syntax/API issues cleanly) AND formalize additional exact algebraic/combinatorial lemmas in `Init`-only Lean 4.37.1 (`lake build --wfail` + `leanchecker --fresh` PASS, 0 `sorry`, 0 `axiom`).
3. Verify any finite/exact constructions in Python (`int`, `fractions.Fraction`) across `-I -B`, `-I -O -B`, and `-I -B -W error` (zero bare `assert`s).

### Part B — Exact Algebraic Escape Theorem Beyond the Two-Block `w=8` `d <= 24` Cofactor Wall
1. Taking `OPUS_V22`'s exact cofactor logical wall for abelian two-block `w=8` lifts (`d <= 24`) and `CLOUD37_ULTRA`'s rectangular pair-partition lifts (`[[1512,382,24]]` at `145.52` and `[[1584,176,23]]` at `58.78`):
   - Prove an exact structural theorem identifying the minimal algebraic escape (3-block / non-abelian / twisted rectangular lift / higher-degree quotient ring) required to lift the cofactor logical ceiling strictly above `d = 24` at `w = 8` (and push `w = 6` toward its `~87.1` ceiling).
   - Exhibit explicit exact algebraic family equations + exact small-parameter sanity check in Python (`int`/`Fraction`, fast CPU `< 30s`) showing the cofactor obstruction vanishes and estimating the achievable `kd^2/n` ceiling rigorously.
   - Formalize the core algebraic cofactor/rank identity in `Init`-only Lean 4.37.1 (`leanchecker --fresh` PASS).

### Part C — SOP-27 Recursive "Why?" Peel & Publication-Grade Verdict
- Run a strict SOP-27 peel (T1–T4 false-bedrock sieve) on Parts A and B, tagging novelty honestly (`N0`/`N1`/`N2`), exact scope, and listing every compiled Lean theorem and Python verification SHA-256.
- Write the full clean report to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v23_pure_math/OPUS56_V23_PURE_MATH_FRONTIER_REPORT.md`
  (and include a `SHA256SUMS` manifest inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v23_pure_math/deliverable/` if standalone artifacts are produced).

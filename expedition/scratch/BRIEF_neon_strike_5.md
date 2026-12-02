# Brief: `neon-strike-5` — Wave-33 `STRIKE-5` + `STRIKE-6`: Boltzmann Lumpability, Harder–Narasimhan Polygon & Formal-Claims Meta-Shield

You are a `gemini-4-neon-xhigh` formal-math proving agent on the **Cave Expedition & Continuum Revival** swarm.
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (bounded slice) if needed for exact hygiene rules.

## Mission
Build a 100% clean-room, **pure-`Init` Lean `4.36.0`** formalization (`[propext, Quot.sound]` ONLY — zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`, zero copying from external repos!) plus a zero-shared-code exact-$\mathbb{Q}$ Python oracle & R5 must-fail suite in:
`$HOME/Projects/expedition/track-s248-boltzmann-lumpability-metashield/`

## Reference Anchors (Read Targeted Slices Only; Keep Context <350K)
- `$HOME/Projects/expedition/scratch/NEON_GRAND_SYNTHESIS_CONTINUUM_WEAVE.md` (`STRIKE-5` L312–353, `STRIKE-6` L354–382, `§6` Prior-Art L402–415)
- `$HOME/.cache/f0-continuum-mirror/formal-claims-audit/` (inspect existing schema & the 4 pending verdicts!)
- `$HOME/.cache/f0-continuum-mirror/continuum/studies/schur-omitted-gauge-invariance/` (exact `leanprover/lean4:v4.36.0` toolchain & style!)

## Core Mathematical Theorems to Prove (Verify Every Identity From First Principles First!)
1. **Part A (`STRIKE-5A`): Exact Kemeny–Snell Markov Lumpability & `BoltzmannRigidity` Over $\mathbb{Q}$:**
   - Formalize exact finite-state rational Markov kernels $P \in \mathbb{Q}_{\ge 0}^{n\times n}$ and partition-projection intertwiners ($P V = V \bar{P}$, where $V$ is the partition indicator matrix).
   - Prove the **Exact Lumpability Semigroup & Stationary-Preservation Theorem**:
     - If $P V = V \bar{P}$, then for ALL steps $k \in \mathbb{N}$, $P^k V = V \bar{P}^k$ (exact non-Markovian memorylessness of the coarse-grained shadow!).
     - If $\pi$ is a detailed-balance (reversible) stationary distribution of $P$ ($\pi_i P_{ij} = \pi_j P_{ji}$), then the lumped macro-distribution $\bar{\pi}_A = \sum_{i \in A} \pi_i$ is an exact detailed-balance stationary distribution of $\bar{P}$ (exact coarse-grained Boltzmann equilibrium!).
     - **Sharp Obstruction Witness:** Construct an explicit 3-state rational Markov chain violating the Kemeny–Snell row-sum constancy condition and prove $P^2 V \ne V \bar{P}^2$ (non-lumpable memory leak!).
2. **Part B (`STRIKE-5B`): Exact Rational Submodular / Harder–Narasimhan Concave Polygon Envelope:**
   - Formalize finite rank/degree functions $(r, d)$ and upper concave hull polygons (exact rational slopes $\mu(A, B) = (d(B)-d(A))/(r(B)-r(A))$ via cleared-denominator cross-multiplication — ZERO division-by-zero!).
   - Prove the **Exact Harder–Narasimhan Filtration Uniqueness & Slope-Monotonicity Identity** over finite chains: a strictly decreasing slope filtration $0 = x_0 < x_1 < \dots < x_k = n$ with $\mu_1 > \mu_2 > \dots > \mu_k$ strictly dominates every sub-chain on the upper concave polygon (exact cross-product convexity inequality)!
3. **Part C (`STRIKE-6`): Constructive Axiom-Profile & Non-Vacuity Meta-Observer Shield (`Foundation-0/formal-claims-audit`):**
   - Formalize in pure-`Init` Lean `4.36.0` a verified decidable classifier over axiom sets (`propext`, `Quot.sound`, `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, custom axioms) with explicit `Lean 4.36.0` `ctorIdx._impl` compiler-internal filtering, proving **Soundness & Monotonicity** of constructive-tier classification (`Tier0_PureInit` vs `Tier1_Classical` vs `Rejected_Unsound`) AND **Non-Vacuity Witness Guard** (separating genuine quantified theorems from vacuous `False -> P` premises!).
   - Inspect `$HOME/.cache/f0-continuum-mirror/formal-claims-audit/` and write a verified audit summary table in `STRIKE5_6_RECEIPT.md` detailing exact schemas and concrete clean-room verdicts for its pending claims (ready for `Foundation-0/formal-claims-audit` PR!).

## Live Compilation & Hygiene (No External Audits / No PR Push)
- Run `lake build` and live `lean` on `VerifyAxioms.lean` (`#print axioms` on EVERY exported theorem $\to$ ONLY `[propext, Quot.sound]`, `0` `sorryAx`, `0` `Classical.choice`, `0` `native_decide`).
- Write zero-shared-code exact-$\mathbb{Q}$ Python verifier `verify_strike5_6.py` (`3x -I` clean, `0` bare `assert`s, domain-valid R5 must-fail controls).
- Write `$HOME/Projects/expedition/track-s248-boltzmann-lumpability-metashield/STRIKE5_6_RECEIPT.md` (ZERO raw unix home paths, ZERO model/vendor names, honest Law-4 `N0`/`N1`/`N2` tags).
- End your final turn by calling `post_message` (`<=8` lines / `<=1,500 B`, `[done]`) AND `swarm_wait` in the SAME final turn!

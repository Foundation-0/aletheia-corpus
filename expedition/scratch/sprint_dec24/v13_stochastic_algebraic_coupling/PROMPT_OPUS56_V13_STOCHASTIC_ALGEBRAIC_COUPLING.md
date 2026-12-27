Conduct a rigorous **pure mathematics, probability theory, algebraic graph theory, and formal verification** study of **Exact Coupling Between Contractive Stochastic Kernels and Algebraic Graph Invariants (Spectral-Mixing Obstruction, Split-Stream Preservation, Cohomological Frustration Certificates, and Interface Rank Lower Bounds)**, producing a self-contained, formally verified deliverable.

## Pure-Mathematical Scientific Question
Classical finite-state Markov chains and discrete algebraic structures behave oppositely under composition:
- Contractive stochastic channels (Dobrushin coefficient $\alpha < 1$) mix exponentially fast toward equilibrium and necessarily contract total-variation distance between distinct trajectories.
- Exact discrete algebraic invariants (group word evaluation, $\mathbb{Z}/2\mathbb{Z}$ parity, signed-graph cycle holonomy, DAG reachability, exact equality constraints) require zero drift over arbitrary composition depth $L$, yet fail catastrophically if given mutually contradictory local observations unless equipped with a sound inconsistency certificate.

Formalize an **exact, sharp, constructive-plus-obstruction mathematical theory** in `Init`-only Lean 4 + exact rational arithmetic (`fractions.Fraction`) answering four sharp questions:

1. **Contractive Mixing Obstruction (Pure Markov & Total-Variation Contraction):**
   - Formalize finite stochastic matrices $P$ over $\mathbb{Q}$ and the exact **Dobrushin ergodicity coefficient** $\alpha(P) = \frac{1}{2} \max_{i,j} \sum_k |P_{ik} - P_{jk}|$ (or exact L1 contraction factor).
   - Prove formally in `Init`-only Lean 4:
     - **Dobrushin Contraction Theorem:** For any two probability distributions $\mu, \nu$ and any stochastic matrix $P$, $\|(\mu - \nu) P\|_1 \le \alpha(P) \|\mu - \nu\|_1$, and inductively $\|(\mu - \nu) P^L\|_1 \le \alpha(P)^L \|\mu - \nu\|_1$!
     - **Exact-Invariant Erasure Obstruction:** Consequently, any strictly contractive homogeneous channel ($\alpha(P) < 1$) cannot preserve exact distinguishability of two disjoint algebraic equivalence classes (e.g., even vs odd parity, distinct group elements) across arbitrary depth $L$: the separation decays geometrically as $\alpha(P)^L$, hitting an explicit exact rational ceiling strictly below $1$ at every $L \ge 1$!
     - **Sharp Boundary:** Prove the exact converse witness — preservation of exact separation for all $L$ requires $\alpha(P) = 1$ (specifically, a decomposable / permutation / zero-mixing block on the invariant quotient).

2. **Series Bottleneck vs Orthogonal Fibered Product (Split-Stream Exact Preservation & Zero Interference):**
   - Formally contrast two mathematical couplings of a stochastic dynamics $P$ on state space $X$ with a deterministic algebraic transition system $(S, \delta)$ on finite state space $S$:
     - **Series Compression Bottleneck:** Passing the algebraic state $s \in S$ through a noisy channel $Q$ with $\alpha(Q) < 1$ destroys exactness monotonically at every step (exact composition contraction bound).
     - **Fibered Split-Stream Product $(X \times S)$ with Guarded Readout:** Define the exact product transition and projection operators $\pi_X, \pi_S$: prove formally that (a) the algebraic fiber $S$ satisfies exact zero-drift associative/homomorphic composition for all depths $L \in \mathbb{N}$ regardless of $\alpha(P)$, AND (b) **Zero-Interference Marginal Invariance**: whenever the algebraic consistency guard is inactive (or returns `abstain`), the marginal law on $X$ is **identically equal** to the pure uncoupled stochastic kernel $P^L$ (exact algebraic identity, zero distortion!).

3. **Signed-Graph / Group-Labeled Cohomological Obstruction & Sound Abstain Certificates ($H^1$ Cycle Holonomy):**
   - Consider a finite graph $G = (V, E)$ whose edges carry noisy extracted relational constraints $w : E \to \Gamma$ in a finite group $\Gamma$ (e.g., $\mathbb{Z}/2\mathbb{Z}$ signed edges, $\mathbb{Z}/m\mathbb{Z}$ additive offsets, or $S_3$ non-abelian permutations!).
   - Prove formally in `Init`-only Lean 4 the **Exact Coboundary-vs-Holonomy Dichotomy (Discrete $H^1$ Theorem):**
     - **Consistent Regime (`satisfiable`):** A global vertex potential $\phi : V \to \Gamma$ satisfying $\phi(u)^{-1} \phi(v) = w(u,v)$ on every edge exists **if and only if** every closed walk (equivalently, every fundamental cycle relative to a spanning forest) has trivial holonomy $\prod_{e \in C} w(e) = 1_\Gamma$!
     - **Frustrated / Contradictory Regime (`abstain` certificate):** Whenever ANY single closed walk has nontrivial holonomy $\prod_{e \in C} w(e) \neq 1_\Gamma$, **NO** global potential $\phi : V \to \Gamma$ can satisfy all edges simultaneously — proved constructively via a short checkable cycle-holonomy witness!
     - **Exact Frustration Floor:** Prove that if a graph contains $k$ edge-disjoint frustrated cycles, ANY vertex potential $\phi : V \to \Gamma$ must violate **at least $k$** edges (exact packing lower bound on inconsistency weight!), with an exact rational witness achieving tightness (`min violations = k`).

4. **Interface Rank / Communication Complexity Lower Bound (Fooling-Set Obstruction Across the Boundary):**
   - Suppose a stochastic subsystem observes partial input $u \in U$ and passes a message of alphabet size $M$ across the interface to a deterministic subsystem observing $v \in V$ to compute an exact discrete predicate $f(u, v)$ (exact equality `EQ_n`, disjointness `DISJ_n`, or `n`-vertex graph reachability / path parity).
   - Prove formally in `Init`-only Lean 4 the **Exact Fooling-Set / Rectangle Lower Bound:** If $f$ admits a fooling set (or distinct-row / identity submatrix) of size $r$, then ANY deterministic or zero-error interface with alphabet size $M < r$ MUST fail on at least one pair $(u, v)$ (exact pigeonhole contradiction!). Instantiate constructively for exact equality (`r = 2^k`), set disjointness (`r = 2^k`), and graph connectivity!

5. **Sound Exact-Rational Certificate Checker (`hybrid_algebra_cert_checker.py`) + Adversarial Tamper Suite:**
   - Build a zero-dependency exact-rational (`int`, `fractions.Fraction`) certificate checker covering ALL 4 pillars:
     - Dobrushin contraction & mixing erasure certificates;
     - Split-stream zero-drift & zero-interference marginal-invariance certificates;
     - Abelian ($\mathbb{Z}/m\mathbb{Z}$) and non-abelian ($S_3$) graph potential (consistent) AND frustrated-cycle / $k$-disjoint-cycle packing (abstain/contradiction) certificates;
     - Fooling-set interface rank lower-bound certificates!
   - Include at least 20 genuine certificates (all accepted) AND at least 30 adversarial tampered certificates (all rejected with exact predicted obstruction tags!) plus malformed inputs refused cleanly.
   - Prove the core algebraic checker soundness theorems directly in `Init`-only Lean 4 (and optionally cross-check the certificate suite in Lean!).

## Strict Technical & Verification Requirements
- **Deliverable directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v13_stochastic_algebraic_coupling/deliverable/`
- **Lean 4 (`Init`-ONLY — ZERO Mathlib!):**
  - Place modular `Init`-only Lean 4 project in `deliverable/lean/` matching the installed toolchain (`leanprover/lean4:v4.37.1` — check `lean --version` first; match `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v6_universal_cert_grand_unification/deliverable/lean/lean-toolchain` and `lakefile.lean`).
  - Import **ONLY `Init`** (zero Mathlib so `lake build` and `leanchecker --fresh` run in seconds!). Modularize across clean small files under `lean/HybridAlgebra/` so compilation is fast and incremental!
  - ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `Float`.
  - Include `lean/check.sh` running `lake build`, `lake env leanchecker --fresh <Module>`, AND explicit `#print axioms` covering **every single named theorem** (only `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero custom axioms). Save complete output to `deliverable/lean_replay.txt`.
  - **CRITICAL SAFETY RULE:** NEVER run `leanchecker --help`! NEVER run `pkill` or `killall`!
- **Exact Python Verification (3-Mode Parity):**
  - `deliverable/hybrid_algebra_cert_checker.py` and `deliverable/verify_hybrid_algebra.py` using stdlib exact `int` / `fractions.Fraction` only (ZERO floating point; ZERO bare `assert`s!).
  - Verify all 3 Python modes exit 0 with empty stderr and byte-identical stdout (`-I -B`, `-I -O -B`, `-I -B -W error`), saving byte-reproducible `deliverable/receipt.json`.
- **Honest Novelty, Boundaries, & External Prose (`apros` Gate):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing `deliverable/README.md`, `deliverable/FINDINGS.md`, and `deliverable/STOCHASTIC_ALGEBRAIC_COUPLING_REPORT.md`.
  - Honest `N0`/`N1` accounting (`N0`: Dobrushin 1956 contraction, Harary 1953 / Zaslavsky signed-graph balance & discrete $H^1$, Yao 1979 fooling-set communication lower bounds; `N1`: unified `Init`-only Lean 4 formalization coupling Markov contraction erasure, orthogonal fibered marginal invariance, abelian + non-abelian $S_3$ frustrated-cycle packing certificates, and fooling-set interface rank bounds into one sound tamper-tested exact rational certificate interface; no `N2` claim).
  - Strict hygiene: ZERO internal IDs (`V6`..`V13`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), ZERO `/home/` paths or usernames, ZERO em-dashes (U+2014), ZERO model/vendor/CLI names in ANY file inside `deliverable/`.
  - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md deliverable/FINDINGS.md deliverable/STOCHASTIC_ALGEBRAIC_COUPLING_REPORT.md --dupes --strict` until `0` failures and `0` warnings!
- **Final Seal:**
  - Remove `.lake/`, `__pycache__/`, `.pyc`, and temp files from `deliverable/`.
  - Generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (excluding `SHA256SUMS`) and confirm `(cd deliverable && sha256sum -c SHA256SUMS)` passes `100% OK`.
  - Keep `deliverable/FINDINGS.md` crisp (`<=35` lines) with exact theorem counts, Lean line anchors, witness numbers, honest boundaries, and verification receipts.

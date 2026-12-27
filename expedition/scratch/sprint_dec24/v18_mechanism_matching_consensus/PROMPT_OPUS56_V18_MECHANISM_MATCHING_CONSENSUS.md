# Formal Pure-Mathematics Study: Social Choice Impossibility, Incentive-Compatible Mechanism Design, Stable Matching Lattices, and Byzantine Consensus Walls

## Mission
Build a completely self-contained, library-free (`Init`-only Lean 4.37.1, ZERO Mathlib) formalization and exact-rational/combinatorial certificate suite proving four foundational theorems governing **collective choice, incentive compatibility, two-sided matching, and fault-tolerant consensus** over finite discrete domains and $\mathbb{Q}$.

Every theorem must be proved cleanly over finite combinatorics and exact rational arithmetic ($\mathbb{Q}$), accompanied by concrete witnesses on BOTH sides of every sharp boundary and explicit counterexamples refuting common informal claims.

## Four Mathematical Pillars (Pure Mathematics, Game Theory & Distributed Consensus)

### Pillar 1 — Arrow's Impossibility Theorem, Condorcet Cycles & Strategic Manipulation
- Formalize finite strict preference profiles over a finite set of alternatives $A$ ($|A| \ge 3$) and finite voter set $V$:
  - **Arrow's Impossibility Theorem (General Finite Proof, `Init`-only!):** Prove that every social welfare function $F$ mapping strict preference profiles to strict total orders on $A$ ($|A| \ge 3$) that satisfies **Pareto Unanimity** and **Independence of Irrelevant Alternatives (IIA)** MUST be **dictatorial** ($\exists i \in V$ such that $F(P) = P_i$ for all profiles $P$)!
  - **Condorcet Cycle & Pairwise Majority Obstruction:** Certify the exact 3-voter, 3-alternative Condorcet majority cycle ($a \succ b \succ c \succ a$), and prove that **single-peaked profiles** (Black's Median Voter Theorem for odd voter counts!) restore transitivity and guarantee a Condorcet winner!
  - **Strategic Manipulation Counterexamples (Finite Gibbard-Satterthwaite Obstructions):** Prove explicit certified witnesses showing that Plurality, Borda Count, and Instant-Runoff Voting each admit strictly profitable strategic misreporting, AND certify the exact boundary where dropping strictness or restricting to 2 alternatives (simple majority) restores strategy-proofness (May's Theorem / binary majority)!

### Pillar 2 — VCG (Vickrey-Clarke-Groves) Truthfulness & Budget-Balance Impossibility (Green-Laffont / Bilateral Trade)
- Formalize finite social-choice allocation sets $\Omega$, quasilinear agent valuations $v_i : \Omega \to \mathbb{Q}$, and transfer rules $t_i : \mathcal{B} \to \mathbb{Q}$:
  - **Exact Groves / Clarke Pivot Dominant-Strategy Incentive Compatibility (DSIC):** Prove that any Groves transfer $t_i(b) = h_i(b_{-i}) - \sum_{j \ne i} b_j(\omega^*(b))$ with welfare-maximizing allocation $\omega^*(b) \in \arg\max_{\omega \in \Omega} \sum_j b_j(\omega)$ makes truthful reporting ($b_i = v_i$) a **weakly dominant strategy** for every agent $i$!
  - **Clarke Pivot Individual Rationality & No-Deficit:** With Clarke pivot $h_i(b_{-i}) = \max_{\omega} \sum_{j \ne i} b_j(\omega)$ (assuming nonnegative valuations $v_i(\omega) \ge 0$), prove **individual rationality** ($u_i \ge 0$ for truthful bidders) AND **weak budget balance / no deficit** ($\sum_i t_i(b) \ge 0$, every payment $t_i(b) \ge 0$)!
  - **Exact Budget-Balance Impossibility (Green-Laffont / Bilateral Trade Obstruction):** Prove an explicit finite domain witness over $\mathbb{Q}$ demonstrating that **NO mechanism** can simultaneously achieve allocative efficiency, dominant-strategy truthfulness, individual rationality, AND exact zero-sum budget balance ($\sum_i t_i = 0$): show exact strictly positive Clarke surplus burned on a concrete public-project / 2-item auction instance, and prove that rebating the surplus back to participants strictly breaks dominant-strategy truthfulness!

### Pillar 3 — Gale-Shapley Stable Matching, Extremality, Rural-Hospitals Theorem & Manipulation Asymmetry
- Formalize finite two-sided strict preference instances (proposers $P$, receivers $R$, allowing incomplete / unequal-size lists):
  - **Deferred Acceptance Termination, Feasibility & Exact Stability:** Implement exact executable Gale-Shapley Deferred Acceptance in Lean 4, prove termination in $\le |P|\cdot |R|$ rounds, prove the output is a valid matching, and prove **zero blocking pairs** (every preference instance admits at least one stable matching!).
  - **Proposer-Optimal / Receiver-Pessimal Extremality:** Prove that Deferred Acceptance assigns every proposer their **strictly best** partner attainable in ANY stable matching (and every receiver their **strictly worst** stable partner)!
  - **Rural-Hospitals / Lone-Wolf Invariance Theorem:** Prove that the exact set of matched proposers and matched receivers is **identical across ALL stable matchings** (any agent unmatched in one stable matching is unmatched in every stable matching!).
  - **Exact Strategy-Proofness Asymmetry:** Prove that proposer-optimal DA is **strategy-proof for proposers** (no proposer can strictly improve by misreporting their preference list — proved in full generality or for finite certified domains + general blocking-chain proof!), AND certify an exact minimal counterexample (`3 x 3` or `2 x 2` with truncation) where a **receiver strictly improves** by truncating/misreporting their list!

### Pillar 4 — Exact $3f + 1$ Byzantine Fault-Tolerance Consensus Wall & Quorum Intersection
- Formalize finite $n$-node distributed protocols with up to $f$ arbitrary (equivocating) Byzantine faults and honest safety/validity/agreement predicates:
  - **Exact $n \le 3f$ Byzantine Consensus Impossibility Wall (Split-Brain Indistinguishability):** Formalize the exact 3-general (`n = 3, f = 1`) and general 3-block partition (`n <= 3f`) indistinguishability proof: prove that NO deterministic protocol (for any number of rounds) can guarantee both **Agreement** (all honest nodes decide identically) and **Strong Validity** (if all honest nodes start with $v$, honest nodes decide $v$) when $n \le 3f$!
  - **Exact Quorum-Intersection Safety Theorem (`n >= 3f + 1`):** Prove that for quorum size $q$ with $2q > n + f$ (in particular $n = 3f + 1, q = 2f + 1$), EVERY pair of quorums $Q_1, Q_2$ intersects in at least $f + 1$ nodes, hence contains **at least one guaranteed honest node** (`|Q_1 ∩ Q_2 \ F| >= 1`), proving safety against conflicting commits (single-honest-witness lock) AND liveness under $f$ crash/omission failures ($n - f \ge q$)!
  - **Sharp Threshold Witnesses (`n = 3f` Failure vs `n = 3f + 1` Safety) & Authenticated (`2f + 1`) vs Unauthenticated (`3f + 1`) Distinction:** Certify concrete witnesses at $f = 1$ ($n = 3$ split-brain failure vs $n = 4, q = 3$ guaranteed intersection) and $f = 2$ ($n = 6$ failure vs $n = 7, q = 5$ safety), and explicitly prove the exact weakening under crash-only faults ($n \ge 2f + 1$ suffices when equivocation is forbidden — highlighting why equivocation, not silence, drives the extra $f$ nodes!).

## Strict Engineering & Verification Requirements
1. **Directories:**
   - Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v18_mechanism_matching_consensus/`
   - Seal final clean deliverable in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v18_mechanism_matching_consensus/deliverable/`
2. **Environment Constraints:**
   - Export on every shell command: `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4`
   - NEVER run `pkill`, `killall`, or `leanchecker --help`.
3. **Lean 4.37.1 (`Init`-only, ZERO Mathlib):**
   - Put Lean project in `deliverable/lean/` with `lean-toolchain` (`leanprover/lean4:v4.37.1`), `lakefile.lean` (or `lakefile.toml`), `lake-manifest.json`, clean modular `MechanismConsensus/*.lean` files, sound executable certificate checker `Checker.lean` + verified certificate suite theorems, and `check.sh`.
   - ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`, or warnings.
   - `check.sh` MUST run `lake build` (with `--wfail`), `leanchecker --fresh` (NEVER `--help`!), and `#print axioms` on EVERY declared theorem confirming only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Save full output to `deliverable/lean_replay.txt`.
   - Remove `deliverable/lean/.lake/` BEFORE sealing `SHA256SUMS`!
4. **Exact-Rational Python Certificate Checker & Tamper Suite (Pure Stdlib, ZERO bare `assert`s):**
   - Write `deliverable/mechanism_consensus_cert_checker.py` and `deliverable/verify_mechanism_consensus.py` using ONLY Python standard library (`fractions.Fraction`, `json`, `hashlib`, etc., `0` `ast.Assert` statements!).
   - Generate `deliverable/certificates.json` covering all 4 pillars: genuine certificates (accepted by BOTH Python and the Lean kernel!), tampered certificates (rejected with exact structured fault tags matching between Python and Lean!), and malformed schema inputs (refused cleanly by Python).
   - Verify 3-mode Python parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) byte-for-byte identical, `0` bytes stderr, saving receipt to `deliverable/receipt.json`.
   - **NO `.html` files** (CodeQL safety).
5. **External Prose & Hygiene (`apros` Gate — Mandatory):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before writing `deliverable/FINDINGS.md` (`<= 35` lines with exact theorem counts, verified Lean file:line anchors, concrete witnesses, honest scope/limits, and `N0`/`N1` tags), `deliverable/README.md`, and `deliverable/MECHANISM_MATCHING_CONSENSUS_REPORT.md`.
   - Enforce strict hygiene across ALL files in `deliverable/`: zero `/home/` paths, zero usernames, zero em-dashes (U+2014 `—`), zero internal tracking IDs (`V1`..`V20` word-boundary, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), zero model/vendor/CLI names, honest `N0`/`N1` attribution (zero `N2` claims).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on all 3 Markdown files until ALL THREE pass with `0 failures, 0 warnings`.
6. **Clean & Seal `SHA256SUMS`:**
   - Remove all `.lake/`, `__pycache__/`, and `.pyc` files from `deliverable/`.
   - Generate `deliverable/SHA256SUMS` (sorted relative paths, excluding `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS` passes 100% OK.

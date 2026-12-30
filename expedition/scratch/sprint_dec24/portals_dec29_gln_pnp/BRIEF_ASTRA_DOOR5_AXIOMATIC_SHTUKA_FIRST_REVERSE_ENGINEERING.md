# Codex Astra Frontier Strike — Door 5: Axiomatic Shtuka-First Reverse Engineering (Non-Arithmetic Models, Exact Algorithms, Effective Finite-Rank Axioms & Lean 4 Core) (`LPI-425`)

**Core Inversion (PI Directive):** Instead of fighting through 18.2M lines to construct `ShtukaCondition` and `ShtukaOf`, **START WITH THEM AS THE BASE DEFINITION / AXIOMATIC BEDROCK** and reverse-engineer:
1. What **minimal exact algebraic & computational axioms** survive when you strip ultrafilters and $\mathbb{Q}_\ell$,
2. What **new mathematical, algorithmic, and AI/inference worlds** open directly forward from those axioms,
3. **Exact-$\mathbb{Q}$ R4 3/3 proofs & executable prototypes** proving which forward unlocks are REAL (`PASS`) and which hit sharp obstructions (`COUNTEREXAMPLE` / `LAW5_NO_FORCED_BRIDGE`)!

**Strict Discipline (Laws 2, 3, 4, 5):**
- Work directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door5_axiomatic_forward/` (create it).
- `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`. Exact rational arithmetic (`Fraction`, `int`, exact linear algebra) + R4 3/3 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s).

## Primary T0 Inputs
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/PI_UPLOADED_SHTUKA_EXPOSITION_TRANSCRIPT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/SHTUKACONDITION_AND_SCHOLZE_MO_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/raw_shtuka_src/`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door4_extremal_rigidity/DOOR4_EXTREMAL_RIGIDITY_REPORT.md` (if finished)

## 4 Concrete Forward Constructions From Axiomatic `(ShtukaCondition, ShtukaOf)`
1. **Forward Engine 5A — Exact Classification & Moduli Algorithm for `ShtukaCondition` (`verify_shtukacondition_moduli.py`, R4 3/3):**
   - Start literally from `Results/Clauses/Shtukas/Defs.lean:221-235` (`ShtukaCondition`).
   - **Prove & verify computationally:** Does `left_const + compact + modification` over dense $\mathcal{T}$ classify `ShtukaCondition` bijectively as a finite path of jet filtrations $0 = P_0, P_1, \dots, P_{m-1}, P_m = 0$ jumping at $a_1 < \dots < a_m$ with exact relative positions $\operatorname{pos}(P_{i-1}, P_i) = \lambda_i$?
   - Compute the exact realizability polytope / Horn-Klyachko obstructions for $n = 2, 3, 4$ and $m = 2, 3, 4$ legs in exact rational/integer arithmetic! Show **which leg-type tuples $(\lambda_1, \dots, \lambda_m)$ admit solutions vs are IMPOSSIBLE** (sharp realizability theorem!), and generalize to **2D multi-scale legs on $\mathbb{R}_{>0}^2$** (testing exact path-independence / Yang–Baxter / cocycle compatibility at leg crossings!).
2. **Forward Engine 5B — Axiomatic Effective (Ultrafilter-Free) `ShtukaOf`: Turning Axiom 6 into a Polynomial-Time Canonicalization & Invariant-Discovery Algorithm (`verify_axiomatic_shtuka_algo.py`, R4 3/3):**
   - Take Axioms 1 (`low` height) + 5 (`short` generators) + 6 (`unique`) WITHOUT ultrafilters — over finite-dimensional positive-definite / lattice / flag spaces (`Kempf–Ness` / `Operator Scaling` / `John-Löwner` / `Bregman-LogDet` height!).
   - **Test the Forward Deductions Directly:**
     - **(i) Tensor Product Functoriality:** Given two algebra representations $(A_1, \mathcal{F}_1)$ and $(A_2, \mathcal{F}_2)$ with unique extremal lattices $Y_1^*, Y_2^*$, verify whether the unique extremal lattice of $A_1 \otimes A_2$ equals $Y_1^* \otimes Y_2^*$ (exact equality in $\mathbb{Q}$!) — and construct a sharp counterexample if convexity/semisimplicity is broken!
     - **(ii) Canonical Isomorphism / Orbit Recovery:** Given an unknown basis scramble $g \cdot \mathcal{F} \cdot g^{-1}$ of a non-Abelian group/Lie algebra representation, does solving the Axiom-6 extremal problem (`min height s.t. generators short`) **deterministically recover the exact canonical basis up to orthogonal/unitary gauge**?! Test exact error / condition number across $S_3, S_4, A_4, Q_8, \mathrm{SL}_2(\mathbb{F}_3)$ vs scrambled nulls!
3. **Forward Engine 5C — "Shtuka-First" Compute & Inference Architecture Specification (Zero-Interference Scale-Leg Computation + Axiom-6 Canonical Metric):**
   - Start from `(ShtukaCondition, ShtukaOf)` as an **architectural design axiom** for a brand-new computational layer (completely bypassing transformer quadratic attention and dense MLP drift!):
     - **Scale-Leg State Machine (`ShtukaCondition`):** State is a jet filtration $T(\mu)$ (nested hierarchical precision/concept subspaces!) that is **strictly identity-propagated ($O(1)$ zero compute!) everywhere except at sparse discrete legs $a_i$**, where a typed modification of bounded relative position $\lambda_i$ updates the filtration while obeying exact conservation $\sum \mathrm{wt}(\lambda_i) = 0$.
     - **Axiom-6 Self-Dual Gauge (`ShtukaOf`):** Every representation block enforces the unique minimum-height short-operator gauge so composition ($xy$), inversion/duality ($\tau$), and multi-step rollout ($F^j$) have **zero cumulative norm drift**!
   - Run an exact-arithmetic multi-step rollout benchmark (`L = 16, 64, 256, 1024` steps!) comparing **(a) Shtuka-First Axiom-6 self-dual gauge + leg-localized updates** vs **(b) unconstrained residual/matrix rollout** vs **(c) matched random-gauge null** on exact drift, inversion error, and active FLOPs/operations!
4. **Forward Engine 5D — Pure Lean 4 Axiomatic Core (`AxiomaticShtukaCore.lean`):**
   - Write a clean, self-contained, zero-`sorry` Lean 4 core defining the minimal axiomatic interface (`AxiomaticShtukaCondition`, `AxiomaticExtremalLattice`) and proving forward from the axioms:
     - Uniqueness ⇒ Automorphism/Transport Equivariance,
     - Uniqueness ⇒ Self-Duality under an invariant involution $\tau$,
     - Uniqueness ⇒ Tensor Compatibility,
     - Exact `ShtukaCondition` piecewise-constancy & global leg-weight conservation $\sum \mathrm{wt}(\lambda_i) = 0$!
   - (Record compile status honestly — do NOT build if GPU busy; `lean` check only if idle & fast, else mark `uncompiled_source` ready for our idle-GPU Lean batch!)

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door5_axiomatic_forward/DOOR5_AXIOMATIC_SHTUKA_FIRST_REPORT.md` ending with `# VERDICT: DOOR5_AXIOMATIC_FORWARD_COMPLETE`.

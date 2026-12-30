# Codex Astra Frontier Strike — Door 4: The Standalone Axiom-6 Extremal Rigidity Engine (`ShtukaOf` + `ShtukaCondition` Bare Operators in Exact Q & Lean 4)

**Origin:** Directly extracted from `ShtukaTheory.Statement.ShtukaOf` (`raw/mit_gln_challenge.lean:28665-28690`) and `ShtukaCondition` (`shtuka_legs_door/PI_UPLOADED_SHTUKA_EXPOSITION_TRANSCRIPT.md`).
**Key Design Goal:** Build a **100% STANDALONE, ZERO-DEPENDENCY-ON-18M-LINES** breakthrough theorem + executable exact-Q engine + zero-`sorry` Lean 4 proof (ready for `Foundation-0/math0`!) capturing the TWO deepest bare operators uncovered by our SOP-27 Why-Peel!

**Strict Discipline (Laws 2, 3, 4, 5):**
- Work directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door4_extremal_rigidity/` (create it).
- `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`. Exact arithmetic (`int`, `fractions.Fraction`, exact rational linear algebra) + R4 3/3 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s).
- Do NOT run `lake build` if GPU is busy; if GPU is idle and `MemAvailable >= 12 GiB`, you MAY verify the standalone Lean 4 file with `lean` / `lake env lean` in a small isolated scratch package (and clean `.lake/` afterwards if large!), OR mark clearly as `uncompiled_source` if not compiled.

## Bare Operator 1: The Axiom-6 Extremal Rigidity Meta-Theorem (`Low + Short => Unique => Transport + Algebra + Trace Self-Duality`)
In `ShtukaOf` (`Challenge.lean:28665-28683`), **Axiom 1 (`low` height)** + **Axiom 5 (`short` Frobenius generators)** UNIQUELY determine the lattice family $Z$ (**Axiom 6**), and **Axiom 4 (Frobenius-dilation transport)** + **Axiom 7 (multiplicativity + trace self-duality)** hold on that unique object!
1. **Abstract & Prove the Exact Finite-Dimensional Meta-Theorem (Standalone `N1`/`N2`):**
   - Strip away $G_K$, $\mathbb{Q}_\ell$, and ultrafilters (Law 5 Stage A→B): Let $(A, \tau)$ be a finite-dimensional algebra with non-degenerate symmetric trace $\tau(xy)=\tau(yx)$, equipped with a convex height/complexity functional $\mathrm{ht}(Y)$ on lattices/norms/inner-products/filtrations $Y$, and a finite set of bounded operators $\mathcal{F} = \{F_\alpha\}$ with scale exponents $a_\alpha$.
   - **Prove two rigorous theorems:**
     - **(a) Abstract Uniqueness-Forces-Symmetry Theorem (Exact Lean 4 Target):** If $\mathcal{P}(Y)$ is a predicate (`low + short`) with a **unique** inhabitant $Y^*$ (up to equivalence `~`), then ANY involution/automorphism/monoid action $\Phi$ on candidate structures that preserves $\mathcal{P}$ (e.g., $\tau$-duality $Y \mapsto Y^\tau$, conjugation transport $\mathrm{Ad}(F^j)$ paired with scale shift, or intersection/product closure $Y \mapsto Y \cap (x^{-1} Y)$) MUST fix $Y^*$ up to `~`! Isolate the **EXACT minimal algebraic hypotheses** required so that `low + short + unique` literally forces:
       1. Conjugation-dilation transport,
       2. Multiplicative subalgebra closure (`1 in Y_0`, `x in Y_a, y in Y_b -> xy in Y_{a+b}`),
       3. Exact $\tau$-self-duality (`Y = Y^\tau`)!
     - **(b) Concrete Finite-Dimensional Realization (Over $\mathbb{Q}$ / $\mathbb{R}$ — Kempf–Ness / John Ellipsoid / Polar-Trace Dualization):** Instantiate this on concrete finite-dimensional matrix algebras $M_n(\mathbb{Q})$ / group algebras $\mathbb{Q}[G]$ ($S_3, S_4, D_8, Q_8, \mathrm{SL}_2(\mathbb{F}_3)$)! Test exact geodesic-convex / log-det / nuclear-trace height minimization subject to generator shortness ($\|F_\alpha\|_Y \le c_\alpha$):
       - When does the unique minimizer $Y^*$ satisfy exact $\tau$-self-duality $Y^* = (Y^*)^\tau$, exact submultiplicativity, and exact $\mathrm{Ad}(F_\alpha^j)$ isometry?!
       - **CRITICAL ADVERSARIAL CHECK (Law 3):** Construct **sharp minimal counterexamples** where dropping semisimplicity, nondegeneracy of $\tau$, or strict convexity breaks uniqueness OR breaks self-duality / algebra closure!
2. **Exact-$\mathbb{Q}$ Verification Oracle (`verify_extremal_rigidity_engine.py`, R4 3/3):**
   - Implement exact rational tests on concrete semisimple & non-semisimple algebras + exact witness checks + planted-fault counterexamples!
   - Also test **Bare Operator 2 (`ShtukaCondition` 2D Möbius Bifiltration Relative Position `pos(P, Q)` & Dilation-Leg Conservation):**
     - Implement `pos(P, Q)` via $d_{ij} = \dim(P^i \cap Q^j)$, $m_{ij} = d_{ij} - d_{i+1,j} - d_{i,j+1} + d_{i+1,j+1}$ in exact `Fraction`/exact rank arithmetic over $\mathbb{Q}$!
     - Prove & test exact invariants of `ShtukaCondition`:
       - Exact sum of multiplicities $\sum_{i,j} m_{ij} = n$ (Schubert/Jordan conservation),
       - Exact antisymmetry $\operatorname{pos}(Q, P) = -\operatorname{pos}(P, Q)$,
       - Exact global degree-zero / compact-support conservation law across ALL legs: $\sum_{\text{legs } r} \sum_{v \in \lambda_r} v = 0$!
       - **Check the sharp obstruction:** For a map $T : \mathbb{R}_{>0} \to \{\text{jet filtrations of } D\}$ satisfying `ShtukaCondition` (locally constant from the left + trivial outside compact $[a_1, a_m]$), characterize the EXACT moduli space of valid leg-modification sequences $(\lambda_1, \dots, \lambda_m)$ — e.g. Horn / Klyachko / Littlewood–Richardson / Hall–Littlewood polygon inequalities for three or more legs!
3. **Standalone Zero-`sorry` Lean 4 Formalization (`ExtremalRigidityShtuka.lean`):**
   - Formalize cleanly in pure Lean 4 (`Init` or Mathlib-free standalone if fastest, OR standard Mathlib `LinearAlgebra`) BOTH:
     - The **Axiom-6 Extremal Uniqueness ⇒ Forced Transport, Multiplicativity & Trace Self-Duality** meta-theorem (with concrete non-vacuous witnesses!), AND
     - The **2D Möbius Relative-Position Conservation Law** ($\sum m_{ij} = n$, antisymmetry, compact-support total-leg-weight vanishing $\sum_r \mathrm{wt}(\lambda_r) = 0$ for `ShtukaCondition`)!
4. **High-Value Unlock Analysis (Math + Compute/AI):**
   - Show concretely how **Axiom-6 Extremal Rigidity** (characterizing canonical zero-drift self-dual representations by minimum-height + generator-shortness rather than unconstrained SGD!) and **`ShtukaCondition` Dilation-Leg Bifiltrations** (exact scale-invariant state except at discrete modification legs obeying global conservation $\sum \mathrm{wt}(\lambda_r) = 0$!) unlock immediate next-wave experiments in `Foundation-0/math0`, `quotient-lp`, and our neural/symbolic architecture work!

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door4_extremal_rigidity/DOOR4_EXTREMAL_RIGIDITY_REPORT.md` ending with `# VERDICT: DOOR4_EXTREMAL_RIGIDITY_CERTIFIED` (or honest partial verdict with exact obstructions).

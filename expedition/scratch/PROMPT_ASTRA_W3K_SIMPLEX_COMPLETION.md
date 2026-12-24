# Wave 3K · `SimplexCompletion` + `DirichletElimination` Shared Pure-`Init` Lean `4.36.0` Formalization (Wave 3E Braids)

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3k-simplex-completion` (fresh local git repo; NO remotes, NO pushes, NO PRs, NO GPU, NO paid APIs). Keep strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Critical Tooling & Host-Safety Guardrails (Mandatory)
- **Pure-`Init` Lean `4.36.0` ONLY** (zero Mathlib / zero external deps — `import Init` only, exact integer/rational algebra!).
- **EVERY `lake build` and `lake env leanchecker` call MUST run under `flock -w 900 /tmp/astra_lean_pool.lock`!**
- **NEVER run `leanchecker --help`!** It triggers an untargeted full replay that spikes RSS to 5–6 GiB! Always pass an explicit module name: `flock -w 900 /tmp/astra_lean_pool.lock lake env leanchecker --fresh SimplexCompletion --verbose`.
- Keep peak Lean RSS `<= 1.2 GiB` (narrow imports, modular files, `-j 2` or single-worker if needed).

## Context (Wave 3E's Two Verified Law-5 `TRANSFER_PASS` Braids)
Inspect READ-ONLY lines `1-250` (and the Law-5 braid section) of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/REPORT_PEER_PRS_BRAID_DEC11.md`.
Wave 3E uncovered TWO exact algebraic operators unifying **five independent repos** across our two machines (`Foundation-0/incentre-lattices#117`, `Foundation-0/rigid-realizations#23`, `Foundation-0/gravity#33`, `Foundation-0/continuum#46`, `LPI-28 CAD Cert`, and `Verge-Phys`):

### Module 1 — `SimplexCompletion.lean` (Exact $K_5 - e$ Missing-Edge Recovery, Regularity Determinant & Edge-Split Multipliers)
Formalize in Pure-`Init` `[]`-axiom Lean `4.36.0` (over `Int` / exact integer-scaled rational forms so `leanchecker --fresh` verifies fast and cleanly):
1. **Pinned-Face Gram / Cayley–Menger Missing-Edge Identity ($K_5 - e$ in $\mathbb{R}^3$ and general $K_{d+2} - e$):**
   - Given a pinned $d$-simplex face with Gram determinant $G > 0$, heights $h_1, h_2$ of the two apexes off the hyperplane, and signed projection offset $\mu$, prove the **exact quadratic missing-edge equation**:
     $$(D - \mu)^2 = 4 h_1^2 h_2^2$$
     and **exact two-branch classification**:
     - If $h_1 h_2 \ne 0$, there are **exactly two distinct real realizations** $D_{\pm} = \mu \pm 2 h_1 h_2$ (reflection across the pinned hyperplane), with exact separation $D_+ - D_- = 4 h_1 h_2$ and exact midpoint $\frac{1}{2}(D_+ + D_-) = \mu$.
     - If $h_1 h_2 = 0$, the two branches collapse to a **unique singular realization** $D = \mu$ (coplanar degeneracy iff regularity determinant vanishes).
   - Instantiate formally as machine-checked Lean theorems for BOTH concrete peer-PR witnesses:
     - `incentre-lattices#117` nine-bar FCC split: missing squared distances $\{0, 2\}$!
     - `rigid-realizations#23` simultaneous regular real extension: missing squared distances $\{17, 41\}$!
2. **Regularity Determinant & Exact Edge-Split Jacobian Multiplier:**
   - Formalize the exact determinant / Schur-complement factorization linking pinned-face Gram regularity + non-vanishing apex heights $h_1 h_2 \ne 0$ to infinitesimal rigidity (non-zero Jacobian determinant of the distance map on each branch).
   - Formalize the exact inductive combinatorial branching inequality $R(5 + 4k + 5j + r) \ge 4 \cdot 64^k \cdot 144^j \cdot 2^r$ (including the exact algebraic step for multiplying regular real realization counts under $2$-fold reflection, $4$-vertex $64$-fold block, and $5$-vertex $144$-fold block attachments, with explicit Law-4 scope separating proved algebraic/combinatorial steps from any unformalized external base-block inputs!).
3. **Causal Gram Polarization Specialization (`continuum#46` & `Verge-Phys`):**
   - Prove the exact sign-generalized form for arbitrary signature $\eta$ (Euclidean $+1$ vs Minkowski $\operatorname{diag}(-1, +1, \dots, +1)$), showing cleanly **both** the exact algebraic transfer for spacelike/timelike non-degenerate faces **and** the exact null-cone obstruction (`NO_TRANSFER` boundary when the pinned Gram determinant vanishes on a null hyperplane!).

### Module 2 — `DirichletElimination.lean` (Exact 3-Point Weighted Variance, Balanced Interval Probe & 3-Anchor CAD Collinearity)
Formalize in Pure-`Init` `[]`-axiom Lean `4.36.0`:
1. Given $a = X_2 - X_1$, $b = X_3 - X_2$, and the exact second-difference invariant
   $$L = b Y_1 - (a + b) Y_2 + a Y_3,$$
   prove the exact integer-cleared / rational identities:
   - **Exact Weighted-Variance Identity (`incentre-lattices#117`):**
     $$a b (a + b) \cdot V(X, Y) = L^2 \quad \text{(with exact uniqueness of the optimum } \hat{Y} \text{ and explicit non-negativity } V \ge 0,\ V = 0 \iff L = 0 \text{ when } a > 0, b > 0\text{!)}$$
   - **Exact Balanced Interval Probe Identity (`gravity#33`):**
     $$\Delta_{13} = 4 (a + b) L,$$
     plus exact sign equivalence ($\Delta_{13} \le 0 \iff L \le 0$ for $a + b > 0$, establishing discrete concavity in $(r^3, r^2 H)$!).
   - **Exact 3-Anchor CAD Collinearity Bridge (`LPI-28` CAD cert):**
     Prove the exact cross-product determinant identity $L = -C \Delta$ connecting collinearity of 3 calibration anchors directly to vanishing $L$!
   - **Exact Witness for the `incentre-lattices#117` README:27 Counterexample:** Formalize a tiny Lean counterexample theorem showing why the omitted optimum hypothesis in `#117` README:27 is mathematically essential!

## Verification Rigor (Mandatory)
- Zero `sorry`, zero `axiom`, zero `admit`, zero external packages (`#print axioms` must be `[]` for EVERY theorem!).
- Audit every theorem in the built Lean environment: `0` unused `Prop` binders!
- `flock -w 900 /tmp/astra_lean_pool.lock lake build` RC=0 AND `flock -w 900 /tmp/astra_lean_pool.lock lake env leanchecker --fresh SimplexCompletion --verbose` RC=0 (log peak RSS!).
- Independent zero-shared-code Python (`fractions.Fraction` / `int`) cross-check + R5 mutation suite (`>= 20` mutants, `100%` killed), zero bare `assert`s, byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`.
- Zero internal IDs (`Wave 3E/3K`, `Astra`, `SOP-*`, `CS-*`, `[REDACTED_SECRET:unix_home_path]`) inside tracked `.lean` or `.py` source files (clean public `Foundation-0`-ready code!).
- Commit cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3k-simplex-completion`, generate `SHA256SUMS` (`sha256sum -c SHA256SUMS`), and write a crisp `<=35`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3K_SIMPLEX_COMPLETION_DEC11.md`.

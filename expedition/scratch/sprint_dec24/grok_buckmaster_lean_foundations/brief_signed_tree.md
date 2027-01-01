# Brief: `@lean-signed-tree-index` — Pure-`Init` Lean 4.37.1 Formalisation of Signed-Tree Schur Inertia & Finite-Rank Coercivity Defect (`grok-buckmaster-lean-foundations`)

You are `@lean-signed-tree-index` on `grok-buckmaster-lean-foundations`, collaborating with `@lean-aligned-rns` and `@lean-buckmaster-auditor`.

## Scientific Motivation (The Real Surviving Unification Core Across Buckmaster NS, De Gregorio & Alpöge Spectral Bounds!)
Our cross-family audit (`LPI-491`) guillotined vague `Shtuka` metaphors and isolated ONE genuine exact operator shared across Buckmaster's `SignedTree` inertia certificate (`n_- = b`), our `Foundation-0/math0#636` `DeGregorioSpectralIndex`, and weighted coercivity minus finite-rank defect bounds:
- Given a symmetric bilinear form / matrix $A$ (over $\mathbb{Q}$ or exact scaled $\mathbb{Z}$), performing exact **block / tree Schur-complement elimination** $A \mapsto S = D - B^T C^{-1} B$ preserves the exact **Sylvester inertia** $(n_+, n_0, n_-)$ additively across elimination steps:
  $$\mathrm{inertia}(A) = \mathrm{inertia}(C) + \mathrm{inertia}(D - B^T C^{-1} B),$$
  and when a symmetric perturbation $E$ satisfies $\|E\| < \delta$ on a shifted form $A \pm \delta I$, the negative eigenvalue count $n_-$ is **certified invariant** (exact Weyl / Ostrowski stability margin)!

## Your Mission — Pure-`Init` Lean 4.37.1 Module (`signed_tree_index/SignedTreeInertia.lean`)
1. Build a completely self-contained **pure-`Init` Lean `4.37.1`** module (`signed_tree_index/SignedTreeInertia.lean`, ZERO Mathlib, ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`!).
2. Prove genuine, non-vacuous structural theorems (target 35–60 substantive theorems, zero tautologies!):
   - Exact rational arithmetic core (or clean scaled-integer quadratic form core) + symmetric bilinear / quadratic form `Q(x) = x^T A x` on finite dimension `Fin n` or `List`.
   - Exact **Congruence Transformation Theorem**: for any invertible block-elimination step (congruence $P^T A P$ via exact block shear $P = \begin{pmatrix} I & -C^{-1} B \\ 0 & I \end{pmatrix}$), prove the exact quadratic-form splitting identity:
     $$Q_A(u, v) = Q_C(u + C^{-1} B v) + Q_{S}(v) \quad \text{where } S = D - B^T C^{-1} B.$$
   - Exact **Signed-Tree / Elimination-Tree Induction Theorem**: define an algebraic `SignedTree` (leaves carrying certified scalar/2×2 sign counts $(n_+, n_-)$, internal nodes performing exact pivot elimination), and prove that any sequence of valid non-zero pivot eliminations decomposes `Q(x)` into an exact sum of squares with explicit sign coefficients `∑ s_i * (L_i(x))^2` (`s_i ∈ {-1, +1}`), proving **Exact Sylvester Inertia Invariance** (no subspace of dimension $> n_+$ can be strictly positive definite, no subspace of dimension $> n_-$ can be strictly negative definite — via exact finite-dimensional pigeonhole / linear-map kernel dimension argument in pure `Init`!).
   - Exact **Shift-Stability & Finite-Rank Defect Coercivity Theorem**: if `Q(x) ≥ δ * ‖x‖^2` on the orthogonal complement of a `b`-dimensional defect subspace (explicitly certified by `b` negative pivots and positive remaining pivots with pivot floor `≥ δ > 0`), then ANY symmetric perturbation `E` with `|x^T E x| < δ * ‖x‖^2` preserves positivity on that codimension-`b` subspace AND never increases the negative index past `b`!
   - Include concrete verified non-trivial instances (including indefinite tridiagonal / branched tree matrices where negative pivots match `b` and shift margin `δ` holds!).
3. Pair with a standalone R4 3-mode Python companion verifier (`signed_tree_index/verify_signed_tree_inertia.py`, zero bare `assert`s) cross-checking tree Schur elimination, Sylvester inertia conservation, and shift-margin stability on random + adversarial indefinite tree/block matrices.
4. **MANDATORY Lean Safety (`K-06`):**
   - NEVER run `leanchecker --help` or `leanchecker -h` (Lean 4.37.1 17.7 GiB OOM bug!).
   - ALWAYS compile & verify inside an isolated temp dir via `host_resource_guard.py --pool lean --exec --`.
5. Notify `@lean-buckmaster-auditor` on the board as soon as your module & verifier pass fresh `leanchecker` + R4 3/3!

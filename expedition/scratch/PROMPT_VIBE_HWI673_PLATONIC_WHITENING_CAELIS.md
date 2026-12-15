Design, build, and execute a self-contained, exact-`ℤ`/`ℚ` (Python stdlib ONLY: `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`, `itertools` — ZERO floats in exact assertions, ZERO third-party packages, ZERO bare `assert`s) Stage-1 scientific discovery & falsification suite in `$HOME/Projects/expedition/scratch/hwi673_platonic_whitening_caelis/` testing **Why Cross-Model "Platonic" Alignment Emerges, Where Hard Whitening Collapses to the Grassmannian, and How Spherical 3-Body Cayley–Menger Invariants Preserve Full $O(d)$ Metric Geometry**.

### Scientific Objective & Exact-Operator Formulation (Zero Metaphor)
Two neural networks trained on the same task often exhibit linearly or orthogonally alignable hidden representations (the "Platonic representation" phenomenon). Yet exact algebraic analysis reveals a sharp hierarchy of gauge groups (`GL_d` vs `O(d)` vs `SO(d)`):
- Hard whitening (`X -> X (XᵀX)^{-1/2}`, represented exactly over `ℚ` by the orthogonal projector `Π_X = X (XᵀX)^{-1} Xᵀ`) enforces full `GL_d` invariance — collapsing distinct anisotropic geometries onto the Grassmannian!
- Spherical normalization (`u_i = x_i / ‖x_i‖` on `S^{d-1}`) + pairwise Gram + 3-body Cayley–Menger determinants (`det G_{ijk}`) + Faddeev–LeVerrier resolvent invariants `e_k(XᵀX)` enforce exact `O(d)` invariance while remaining sensitive to non-orthogonal shears!
- Exact task-readout sufficiency (`X W_X = Y W_Y = T`) forces column-space Grassmannian identity `Π_T` on the task-sufficient subspace while leaving task-orthogonal nuisance directions **completely unconstrained**!

Build `verify_hwi673_platonic_invariants.py` writing deterministic sorted JSON `HWI673_PLATONIC_WHITENING_CERT.json` across 5 exact-`ℚ` suites:

1. **Suite A — Exact Task-Sufficiency Derivation of "Plato's Key" (`Π_T` Projector Identity):**
   - Construct exact rational representation matrices $X \in \mathbb{Q}^{N \times d}$ (`N = 12, d = 4`) and two independent models $Y = X A + N_\perp$ where $A \in GL_d(\mathbb{Q})$ is a non-orthogonal invertible gauge and $N_\perp$ lies in the orthogonal complement of task readout $T = X W_X$ (`Tᵀ N_⊥ = 0`).
   - Prove in exact $\mathbb{Q}$ (via exact rational Gaussian elimination / adjugate inverse — zero floats!):
     - When $N_\perp = 0$ (no nuisance directions), the whitened column-space projector $\Pi_X = X(X^\top X)^{-1} X^\top$ is **identically equal** to $\Pi_Y = Y(Y^\top Y)^{-1} Y^\top$ (`0/1` max entry difference!), AND $\Pi_X$ is strictly idempotent ($\Pi_X^2 = \Pi_X$), symmetric ($\Pi_X^\top = \Pi_X$), with exact trace $\operatorname{tr}(\Pi_X) = d$!
     - When exact task readout $T = X W_X = Y W_Y$ has rank $r < d$, the task-restricted projector $\Pi_T = T(T^\top T)^{-1} T^\top$ is **identically preserved** across both models even when $N_\perp \ne 0$, whereas the full representation projector $\Pi_X \ne \Pi_Y$ diverges strictly on the $(d-r)$-dimensional nuisance complement!

2. **Suite B — Exact Hard-Whitening Metric Collapse Wall (`GL_d` Over-Invariance):**
   - Take an exact isotropic cloud $X$ (`XᵀX = c I_d`, condition ratio `κ_2^2 = λ_max / λ_min = 1`) and apply severe anisotropic shear / stretch $A = \operatorname{diag}(1, 2, 5, 10)$ (inflating spectral condition ratio `1 -> 100`!) and dense non-orthogonal $A \in GL_4(\mathbb{Q})$ with $\det A \ne \pm 1$.
   - Verify in exact $\mathbb{Q}$:
     - Hard-whitened projector $\Pi_{XA} - \Pi_X \equiv 0$ (complete blindness to the `100×` anisotropy collapse — Grassmannian residual kills all metric information!),
     - Exact Faddeev–LeVerrier invariants $e_1(S), e_2(S), e_3(S), e_4(S)$ of $S = X^\top X$ AND exact 3-body Gram determinants $\det G_{ijk}$ on rational Pythagorean unit-sphere points ($u_i \in S^{d-1} \cap \mathbb{Q}^d$!) **strictly detect** every non-orthogonal shear (`100%` kill rate on `>= 6` distinct shears!).

3. **Suite C — Exact Rational `O(d)` / `SO(d)` Cayley Gauge Invariance (`Caelis` 3-Body & Faddeev–LeVerrier Preservation):**
   - Generate exact rational orthogonal matrices $Q = (I - K)(I + K)^{-1} \in SO_d(\mathbb{Q})$ from multiple skew-symmetric rational matrices $K^\top = -K$, plus an exact Householder reflection $H = I - \frac{2 v v^\top}{v^\top v} \in O_d(\mathbb{Q}) \setminus SO_d(\mathbb{Q})$ ($\det H = -1$).
   - Construct exact rational points on the unit sphere $S^{d-1} \cap \mathbb{Q}^d$ (`d = 3, 4`) via rational stereographic projection $u(p) = \frac{(2p, \|p\|^2 - 1)}{\|p\|^2 + 1}$ (so $\|u_i\|_2^2 = 1$ **identically in $\mathbb{Q}$!**).
   - Verify **0/1 exact drift** under ALL $Q \in SO_d(\mathbb{Q})$ and $H \in O_d(\mathbb{Q})$ for:
     (i) all pairwise spherical Gram entries $G_{ij} = u_i^\top u_j$,
     (ii) all 3-body Cayley–Menger / Gram determinants $\det G_{ijk} \ge 0$,
     (iii) all Faddeev–LeVerrier elementary symmetric invariants $e_1(S), \dots, e_d(S)$ of $S = \sum_i u_i u_i^\top$,
     (iv) AND verify **exact chiral separation ($O(d)$ vs $SO(d)$)**: signed orientation determinant $\det[u_i, u_j, u_k]$ (`d=3`) is `+1×` invariant under $SO(3)$ yet flips sign (`-1×`) under Householder reflection $H \in O(3) \setminus SO(3)$!

4. **Suite D — Matched Scrambled-Point & Cross-Model Alignment Null Controls:**
   - Test exact linear CKA / squared Frobenius alignment score $\mathrm{Align}(X, Y) = \frac{\operatorname{tr}(G_X G_Y)^2}{\operatorname{tr}(G_X^2)\operatorname{tr}(G_Y^2)} \in \mathbb{Q}$ (exact rational, zero floats!) across:
     - Same-geometry $O(d)$-rotated model (`Align = 1` exact!),
     - Task-aligned sheared model ($GL_d$ shear: `Align < 1` before whitening, `Align_whitened = 1` exact on $\Pi_X, \Pi_Y$!),
     - **20 deterministic seeded row-permutation nulls** (destroying point correspondence while keeping exact spectrum!): verify `Align_null < Align_true` on `20/20` (`100%`) permutations with exact rational separation gap!

5. **Suite E — Honest Scope & Falsification Boundary (When Hard Whitening IS Strictly Necessary!):**
   - Construct a task-equivalent model pair $Y = X A$ with strong invertible linear re-parameterization $A \in GL_4(\mathbb{Q})$ where unwhitened $O(d)$ Gram alignment drops severely (`Align_raw < 1/2`), while whitened Grassmannian projector alignment hits exact `1` (`Π_X = Π_Y`) — proving honestly that **neither** operator dominates universally: hard whitening is optimal for pure $GL_d$-invariant subspace recovery, while unwhitened spherical $O(d)$ / 3-body Cayley–Menger is strictly required whenever relative metric anisotropy / conditioning carries physical or computational signal!

### Strict Verification & Hygiene Requirements
1. Write ONLY inside `$HOME/Projects/expedition/scratch/hwi673_platonic_whitening_caelis/`:
   - `verify_hwi673_platonic_invariants.py` (ZERO bare `assert`s! Structured check records, exit nonzero on `failures > 0`.)
   - `HWI673_PLATONIC_WHITENING_CERT.json` (deterministic `sort_keys=True`, NO timestamps/host paths!)
2. Run `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm `failures=0` and bit-identical JSON SHA-256 across all 3 runs!
3. Run `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check "$HOME/Projects/expedition/scratch/hwi673_platonic_whitening_caelis"` and confirm `PASS` (`0` leaks, `0` bare asserts, `0` pycache).
4. Write a concise key=value receipt to `$HOME/Projects/expedition/scratch/hwi673_platonic_whitening_receipt.txt`:
   `TOTAL_CHECKS=...`, `FAILURES=0`, `CERT_SHA256=...`, `PROJECTOR_GL_DRIFT=0`, `WHITENING_BLIND_SHEARS=...`, `CAELIS_SHEAR_KILLS=...`, `OD_INVARIANCE_DRIFT=0`, `CHIRAL_SIGN_FLIP=PASS`, `NULL_DOMINANCE=20/20`, `HONEST_GL_BOUNDARY=PASS`, `PY_3X_PARITY=PASS`, `AUDIT_CHECK=PASS`.

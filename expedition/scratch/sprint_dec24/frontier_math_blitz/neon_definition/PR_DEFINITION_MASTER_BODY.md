# Add standalone pure-Init Lean 4.36.0 proofs: `DefinitionMasterTheorem` and `WdCsdMasterTheorem`

This pull request adds `explorations/rigidity_and_congruence/`, a standalone pure-`Init` Lean 4.36.0 package containing two kernel-checked theorem files, their recorded `#print axioms` audit, and two independent exact rational Python verifiers. Neither Lean module imports Mathlib or Std, and both use zero `sorry`, zero `native_decide`, and zero custom axioms.

## What Is Included

| File | Role | Verification |
|---|---|---|
| `explorations/rigidity_and_congruence/DefinitionMasterTheorem.lean` | 51 theorems on `BareCatZeroCone` rigidity, Woodbury-Schur renormalization, metallic-mean mandatory-negativity towers, and product cones | Lean 4.36.0 `lean -o` (0 errors, 0 warnings), `leanchecker --fresh` pass, 28 headline `#print axioms` standard only |
| `explorations/rigidity_and_congruence/WdCsdMasterTheorem.lean` | 46 theorems on arbitrary-dimension congruence invariance, certified cluster pruning, Kubo-Ando geometric mean optimality, RoPE centralizer folding, and inverse-residual bounds | Lean 4.36.0 `lean -o` (0 errors, 0 warnings), `leanchecker --fresh` pass, 25 headline `#print axioms` standard only |
| `explorations/rigidity_and_congruence/verify_definition_theorem.py` | Independent Python stdlib `int` and `Fraction` verifier (0 floats, 0 bare asserts) | 14/14 checks passed, 8/8 planted faults caught, 3-mode deterministic stdout SHA-256 `f9411b012bf85d6f...` |
| `explorations/rigidity_and_congruence/verify_wd_csd_theorem.py` | Independent Python stdlib `int` and `Fraction` verifier (0 floats, 0 bare asserts) | 10/10 checks passed, 9/9 planted faults caught, 3-mode deterministic stdout SHA-256 `5aa0e4fb474bdba1...` |
| `explorations/rigidity_and_congruence/lean_axioms.out` | Recorded `#print axioms` transcript across all 53 headline theorems | Only `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx` |
| `explorations/rigidity_and_congruence/README.md`, `lakefile.toml`, `lean-toolchain` | Module guide and standalone `leanprover/lean4:v4.36.0` config (`packages = []`) | Matches repository toolchain |
| `explorations/README.md` | Adds index link to `rigidity_and_congruence/README.md` | Index updated |

## Theorem Highlights

### 1. `DefinitionMasterTheorem.lean` (51 theorems, 28 headline `#print axioms` verified)

In any `BareCatZeroCone`, inner-product superadditivity defines a nonnegative defect `coneDefect z u v := inner z (u + v) - inner z u - inner z v`. Theorems 1 through 4 prove an exact `n`-point telescoping identity relating the squared cone-sum norm to the Gram sum plus twice the cumulative defect.

This identity forces positive defect on every Delsarte violation, enforces `c >= -1 / (n - 1)` when defect vanishes, and generalizes the 3-ray tripod to arbitrary `StarPoint n`.

Theorems 5 through 9 certify the equidistant Woodbury-Schur Mobius composition law `(c_k)_j = c_{k+j}`, telescoping determinant `(1 - c)^n (1 + n c)`, monotone conditional variance contraction, and simplex boundary invariance `c = -1/(n - 1) -> c_k = -1/(n - k - 1)`.

Theorems 10 through 13 prove the infinite metallic-mean mandatory-negativity tower for `k >= 1`: strict feasibility margin `(k + 1)^2 (4k + 1) - (3k + 1)^2 = 4 k^3 > 0`, exact oblong thresholds `1 / (m + 1)`, and a complete arbitrary-`k >= 1` primal-dual `iff` PSD characterization (`bipartite_bridge_psd_iff`).

Applying both directions directly gives zero-hypothesis primal PSD proofs and sharp negative ceilings at `k = 1` (`x <= -11/64`) and `k = 2` (`x <= -9/40`).

Theorems 14 through 17 prove the `C_5 <-> k = 1` affine identity `4 r^2 - 2 r - 1 = (2 r - 1)^2 + (2 r - 1) - 1`, the rank-3 chord-cancelling sum-of-squares witness on `C_5`, a zero-sqrt `69/32` four-point non-tree gap on `k = 1`, and `productCone (StarPoint n) euclid2Cone` breaking both cancellation and the four-point tree inequality while leaving `coneDefect` unchanged.

### 2. `WdCsdMasterTheorem.lean` (46 theorems, 25 headline `#print axioms` verified)

Theorems 1 through 8 prove arbitrary-dimension dot-product and key-centroid congruence invariance `(L^T q)^T (L^{-1} k) = q^T k`, constructive Lagrange Cauchy-Schwarz over `Rat`, zero-sqrt cluster pruning soundness (`q^T k <= tau`), and pointwise minimax dominance `min(raw, congruence)`.

Theorems 9 through 16 prove scale-unique diagonal Kubo-Ando geometric mean optimality (`m_i = t * b_i / a_i`) and arbitrary-`n` general non-commuting SPD Kubo-Ando optimality `(tr(G Sigma_Q))^2 <= tr(M Sigma_Q) tr(M^{-1} Sigma_K)` for Riccati-factored `Sigma_K = G Sigma_Q G^T`, with exact attainment at `M = t G`.

Concrete witnesses prove `9 < 10 < 642001/400` (`>178x` vs raw) in the diagonal case and `81 < 97 < inf_diag < 98 < 170` on a strictly non-commuting `2x2` SPD pair (`(Sigma_Q Sigma_K)_{0,1} = 9 != 36`).

Theorems 17 through 20 prove algebraic `2x2` RoPE centralizer commutativity (`c I_2` commutes with `[[a, -b], [b, a]]` across arbitrary `2p` pairs with zero trig), exact key-bias decoupling (`b_k` contributes zero cluster enclosure slack), post-QK-Norm gain-vector folding invariance, and the approximate-inverse residual bound `((L^T q)^T (L_inv d) - q^T d)^2 <= ||q||^2 ||E||_F^2 ||d||^2`.

## Verification Summary

| Check | Result |
|---|---|
| `lean -o` on both `.lean` modules (Lean 4.36.0) | 0 errors, 0 warnings |
| `LEAN_PATH=. leanchecker --fresh` on both modules | Pass (0 errors) |
| `#print axioms` (`lean_axioms.out`) | 53/53 headline theorems use `[propext, Classical.choice, Quot.sound]` only |
| `verify_definition_theorem.py` (3-mode `-I -B`, `-I -O -B`, `-I -B -W error`) | 14/14 checks, 8/8 planted faults, bit-identical stdout |
| `verify_wd_csd_theorem.py` (3-mode `-I -B`, `-I -O -B`, `-I -B -W error`) | 10/10 checks, 9/9 planted faults, bit-identical stdout |

## Scope Boundary

Zero of the six open target conjectures in `[REDACTED_SECRET:private_org_ref]` are claimed proved here. Constructing a full multiplicative, restriction-monotone functional over `Fin 4` remains open. Existing core `lean/` and `explorations/lean/` modules are untouched.

> Automated posting by agentic team with human oversight.

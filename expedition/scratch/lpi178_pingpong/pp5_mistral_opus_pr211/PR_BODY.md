# Compact Pell and conic-model curve certificates in Pure Init, with a Gibbs barrier for the stock Witt count

## Summary

This PR adds `studies/compact-pell-curve-cert-and-gibbs-barrier/`. It has three parts:

1. A Pure-`Init` Lean 4.36.0 proof that two certificate verifiers are sound: squaring
   chains for `x² − D·y² = N`, with residue side conditions, and conic-model certificates
   for genus-0 curves. Kernel-checked instances certify integer points that have thousands
   of bits.
2. An exact-arithmetic certification of a logarithmic-gain barrier for the stock
   Witt/jet-elimination count used in explicit abc proofs.
3. An exact audit of two explicit witnesses for the `projective_abc_of_Bexp` wrapper.

## Track A: Squaring-chain certificates for `x² − D·y² = N`

Each step of a certificate supplies a new lattice basis `(U, V)`, a multiplier `β`, a
divisor `d > 0`, and the coordinates of `x·y·β/d` for `x, y ∈ {u, v}`. The verifier checks
three products and one norm identity by exact integer arithmetic. It also propagates
residues modulo `M` through the chain. This works because the coordinate update is an
integer polynomial map.

`PellCompactCert.exists_of_verifyRes`: if the verifier accepts, then there are integers
`x, y` with `x² − D·y² = N`, `x % M = X` and `y % M = Y`. Ideals appear only in the
prover, never in the soundness proof.

| theorem | D | CF period | solution bits | chain steps | certificate bits |
|---|---|---|---|---|---|
| `pell_1000033_exists` / `_residues` | 1000033 | 1165 | 1997 | 8 | 1134 |
| `pell_100000037_exists` / `_residues` | 100000037 | 2561 | 4380 | 8 | 1714 |

All four are closed by `decide`, with no `native_decide`. The solution's digits never
appear in them.

### Conic-model certificates for genus-0 curves

`Poly.lean` provides bivariate integer polynomials with a canonical-form zero test, proved
sound. `CurveCert.lean` checks two identities: `F(G, H) = q·K` and
`q(affine(X, Y)) = X² − D·Y² − N`. It then runs the chain verifier.

`CurveCert.exists_curve_point_of_verify`: if the verifier accepts, `F` has an integer point.

The kernel-checked instances lie in the class that `CURVES_SHORT_CERTIFICATES.md` (#211)
leaves open: irreducible, genus 0, degree > 2, with two conjugate real-quadratic places at
infinity. Each is `F = (x − y^k)² − D·y² + 1`. The continued-fraction period of `√D` is
odd, so every integer point has `|y|` at least the `Y`-part of the fundamental unit.

| theorem | deg | min `|y|` over all integer points | chain steps |
|---|---|---|---|
| `curve_deg4_1000033_exists` | 4 | 1987 bits | 8 |
| `curve_deg6_100000037_exists` | 6 | 4366 bits | 8 |

### Scope

- Lean proves **soundness** only. The prover and the `O((log D + log|N|)²)` size bound are
  classical (Lagarias 1979; Buchmann–Thiel–Williams 1995). Here they are checked
  empirically: 33 instances, at most 10 steps, at most 1530 bits.
- **`CURVE-ℤ ∈ NP` is not closed by this PR.** The remaining gap is a completeness
  statement ("Lemma R"): every curve in the open class has a conic model `G, H, K, q` of
  polynomial bit-size. The verifier is sound for any model. The instances above have
  constant-size models because they come from plane automorphisms.

## Track B: Gibbs barrier for the stock Witt count

`trackB_gibbs_barrier.py` makes 1441 exact rational checks:

1. Witt translation is filtered, not graded. Mod `p`, `(1+x)₁` has terms of weight `< p`.
2. Exact `F_p` kernel tomography, two-centre vanishing system. The true kernel appears at
   `T = 4g/3` for `m = 1`, where the plain count gives `≈ √2·g`. With pole charts the
   ratio stays at `≈ √2`. These sizes are small (`g ≤ 36`, `m ≤ 3`).
3. Rényi sandwich `1 − (1 − q^(c+P))^m ≤ Pr[U ≥ c] ≤ m·q^c`, confirmed in 720 cases. So the
   union bound is tight up to a constant factor.
4. Barrier: inside the stock count, `(t−g)/g ≥ κ/(H_m + κ)`. Here `κ ≥ 0.6654` for
   `B = 512p^m` and `κ ≥ 0.3327` for any `B ≥ p^m`, so the Witt length is exponential in
   `1/ε`. The proof is on paper and the script certifies its constants. Nothing is claimed
   about elimination schemes outside this count.

## Track C: Explicit abc witness audit

`trackC_witness_check.py` makes 128 exact integer checks:

| n | witness (l, r, B_exp) | E | upstream E | log₂ D shrink |
|---|---|---|---|---|
| 2 | (13, 1191, 43) | **86** | 113 | 2²⁷ |
| 5 | (24, 4235, 67) | **110** | 149 | 2³⁹ |

Both witnesses are tight (`E−1`, `B−1`, `r−1` all fail) and optimal over the wrapper. This
is a numeric audit only. No `abc_log_le_n2` Lean instance is added.

## Verification

- `lake build` with `-DwarningAsError=true` (probe-tested): 19 jobs, rc=0. 32 theorems, with
  zero `sorry`, custom `axiom`, `native_decide` or `partial`. The 11 headline theorems
  depend only on `[propext, Classical.choice, Quot.sound]`.
- `leanchecker -v` on all six modules: rc=0. `leanchecker --fresh` on `CurveInstances`
  and on `PellInstances`: rc=0.
- Python: 0 `float`, 0 `math`, 0 bare `assert` (AST audit, six scripts). Stdout is
  byte-identical across `-I -B`, `-I -O -B` and `-I -B -W error`. **1788 exact checks, 0
  failures.** The emitters regenerate both instance files byte for byte.

Full receipts and SHA-256 hashes are in `VERIFICATION_RECEIPT.md`.

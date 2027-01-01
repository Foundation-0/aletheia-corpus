# Exact operator bridge: two-step VP Schur scan

Status: local certificate only. No pull request was opened and no remote was updated.
`emad-ii/physics`: `HOLD_NO_PR`. No physics note is proposed.

The operator is the two-step variance-preserving coordinate downdate on a 2 by 2 rational Gram. The live value is defined as the product of the scan pivots. The determinant formula is the simplified value of that product. Defining `L` as `(1+ρ a)(1+ρ b) - (ρ c)^2` and then subtracting it from `(1+ρ a)(1+ρ b)` is not the theorem.

## Theorem (Init, Lean 4.37.1)

Classification: N0. The proof is Gaussian elimination of a 2 by 2 matrix, the 2 by 2 determinant, and conjugation invariance of that determinant.

Hypotheses, all rational: `a1^2 + s1^2 = 1`, `a2^2 + s2^2 = 1`, `a1 > 0`, `s1 > 0`, `a2 > 0`, `s2 > 0`, `a2 < a1`. Let `P = [[a, c], [c, b]]`. Define

```text
C = a1^2 P + s1^2 I
D = s1^2 I
scale = a2 / a1
β = 1 - scale^2
ρ = a2^2 / s2^2
```

The downdate of a symmetric matrix `M` on coordinate `k` is

```text
pivot = β + scale^2 M_kk
M_ij := M_ij - scale^2 M_ik M_kj / pivot
```

The live scan applies that map to `C` and to `D`, coordinate 0 then 1, or 1 then 0, and multiplies the pivot ratios. The frozen scan reuses the original `C` for both coordinates and still updates `D`.

(a) Bridge closure. `β I + scale^2 C = s2^2 I + a2^2 P`. Every factor that still carries `(a1, s1)` cancels. Both conditional pivots equal `s2^2`. Both live orders equal `det(I + ρ P)`.

(b) Freeze overshoot. The frozen product equals `(1 + ρ a)(1 + ρ b)`. The live product equals that quantity minus `ρ^2 c^2`. The difference is the missing Schur term `scale^4 (a1^2 c)^2 / s2^4`, which simplifies to `ρ^2 c^2`. For `ρ ≠ 0` the difference is zero if and only if `c = 0`, because a square in `Q` vanishes only at zero.

(c) Orthogonal invariance. Every rational 2 by 2 orthogonal matrix is `[[u, -v], [v, u]]` or `[[u, v], [v, -u]]` with `u^2 + v^2 = 1`. For both families, `det(I + ρ R P R^T) = det(I + ρ P)` whenever `u^2 + v^2 = 1`. The `(0,0)` entry moves by `(b - a) v^2 ∓ 2 c u v`, and that polynomial is not identically zero. So the live gain is invariant and the frozen diagonal product is not.

Finite elimination block, n = 2 and n = 3 only. This is not an inequality for general n. The rearrangement `p (d - S) = coupling^2` is the definition of the Schur complement and is not a theorem. What is proved is the pivot product and one sum of squares.

The elimination pivots multiply to the determinant for a generic symmetric 2 by 2 and a generic symmetric 3 by 3. For a symmetric 3 by 3 the cleared gap is the identity

```text
h00 * (h00*h11*h22 - det H)
  = (h00*h12 - h01*h02)^2
    + h01^2 * (h00*h22 - h02^2)
    + h02^2 * (h00*h11 - h01^2)
    + (h01*h02)^2
```

The signs of the principal minors that would turn this identity into `det` at most the product of the diagonal entries are not proved.

### PR #10 numeric anchor

This is one point of (a) and (b), not a second theorem. Links `(3/5, 4/5)` and `(5/13, 12/13)`, Gram `a = 2`, `b = 1`, `c = 1/5`, `ρ = 25/144`:

- live, both orders: `32761/20736`
- frozen: `16393/10368`
- overshoot: `25/20736`
- cleared: `2*16393 - 32761 = 25`, using `20736 = 2*10368`

The same scan on `diag(2, 1)` has overshoot `0`. Conjugation by `[[3/5, -4/5], [4/5, 3/5]]` is one rational orthogonal of family (c). It preserves the live value `16393/10368` and opens defect `1/144`. The anchor is the stale Woodbury product in the PR #10 Schur scan. It is not the body of `d4()` in `verify_diffusion_operators.py`, and the checked-out `verifiers/` tree here contains `verify_stage2_surprise_peel.py` only.

## What the kernel verified on each side

Physics discrete checks, all exact: the shell identity `((2n+3)² - 9)/4 = n(n+3)` for `n = 0..40`; the three-gap offset `3 = 2*(3/2)` and the failure `3 ≠ 2*(1/2)`; the trace ratio `(72/36)/(48/9) = 3/8`; the hyperbolic witness `a = 5/3`, `b = 4/3`, `a² - b² = 1`, `ω = 41/9`, `m = 40/9`, `ω² = 1 + m²`; the Bernoulli ceiling `4u ≤ (1+u)²` with equality only at `u = 1`; the unit-circle complement `zzᵀ + (I - zzᵀ) = I` at `z = (3/5, 4/5)`; the horizon facts that `27 μ² = 1` has no rational solution (the 3-adic valuation of 27 is odd) and that `4/27 - t(1-t)² = (1-3t)²(4-3t)/27` on the tested rationals; the coefficient relation `48/12 = 4` left after `π²` cancels in `Scal/T²` over `Λ/T²`.

Diffusion schedule and transport checks, all exact: both Pythagorean links; D3 lambdas `0 < 9/16 < 16/9 < 144/25`; half-power nesting `(0, 2, 3, 4)` against the shuffled failure `(0, 3, 2, 4)`; the filter identity `s/(s+λ) ≥ 1/2` iff `s ≥ λ`; stiff betas `(1/1000, 999/1000)` and a three-step extreme chain, both strictly increasing in `λ = (1-ᾱ)/ᾱ`; the Fokker-Planck Lyapunov identity `drift C + C driftᵀ = -a C + a I` at `a = 2` on covariance `[[2, 1/2], [1/2, 1]]`; the guarded Euler step eigenvalues `7/8` and `-3/8`; the mixture contractions `TV(q, g) = (1-s) TV(p, g)` and `χ²(q‖g) = (1-s)² χ²(p‖g)` at `s = 2/5`; the Hone identity `Bᵀ P B = P - I`.

Edge cases that still obey the defect formula: near-singular `c = 7/5` (`det = 1/25`); a cross of `1/10^6` at `ρ = 10^6`; isotropic and weakly correlated grams; the bridges `(20/29, 21/29) → (8/17, 15/17)` and `(84/85, 13/85) → (5/13, 12/13)`. Negative `β` and a reversed signal pair are rejected rather than certified.

## Claimed bridges that fail

| Claim | Witness |
| --- | --- |
| Frozen pivot equals live pivot on the PR #10 Gram | `25/20736 ≠ 0` |
| A 3-4-5 frame change preserves the diagonal shortcut | defect `1/144` |
| Bernoulli variance attains the Gaussian posterior at prior 2, `λ = 16/9` | posterior `16/17 > 1/4`, discriminant `-799` |
| `χ²` is the D7 scale of KL on Bernoulli`(3/4)` | forces `27 = 32` |
| Absorbing mask kernel is the full-support mixture | uniform pushes to `(3/4, 1/4)`; balance products `0` and `1/4` |
| Hone's blend is that probability channel | row sum `7/8`, while `BᵀPB = P-I` still holds |
| Stable eigenvalues imply energy decrease | `J` has eigenvalue `-1` and energy rate `6` |
| Shipped Honeycomb `β = 3/4` is the radial projector | transverse eigenvalue `1/4` |
| Two resolvent passes equal the heat step at the doubled symbol | `4/9 ≠ 1/2` |
| One monotone function of one `β` orders both schedule gains | cumulative `169/144 → 25/9` rises, extra-read `313/169 → 34/25` falls |
| The horizon cubic is a noise schedule | `ρ³ - ρ + 2μ` versus `α² + σ² - 1` |
| The minimum-jerk polynomial lies on the circle | leading square `36 ≠ 0` |

## Diffusion change candidate (do not push)

Stage locally as `D4b_coordinate_freeze_defect`. Do not apply it to the checked-out tree. The statement to add, beside the PR #10 Schur scan rather than inside the current `d4()` Markov/Tweedie check:

For every rational VP pair with `a2 < a1` and every rational Gram `P = [[a, c], [c, b]]`, the live two-step downdate is order-invariant and equals `det(I + ρ P)` with `ρ = a2^2 / s2^2`, the frozen product exceeds it by `ρ^2 c^2`, and `det(I + ρ R P R^T) = det(I + ρ P)` for every rational orthogonal `R`. Part (b) applied to `R P R^T` gives the excess `ρ^2` times the square of the new off-diagonal. The PR #10 point `(32761/20736, 16393/10368, 25/20736)` is the witness at `(3/5, 4/5)`, `(5/13, 12/13)`, and cross `1/5`. The extra elimination identities stop at n = 2 and n = 3. They are not a general-n Hadamard inequality.

## Physics disposition

`HOLD_NO_PR` on `emad-ii/physics`. A rational rotation of a 2 by 2 Gram is part (c) of the diffusion scan theorem. It is not a peer contribution to the occupation algebra, and no remark is staged against that algebra.

## Replay

```text
python3 -I -B emad_diffusion_bridge_kernel.py
```

The receipt lines are the proof log. A nonzero exit means an identity that should hold was rejected.

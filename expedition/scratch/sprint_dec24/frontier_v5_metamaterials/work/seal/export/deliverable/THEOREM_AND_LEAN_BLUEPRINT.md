# Stiffness and mechanisms of planar trusses

A pin joint lets two bars rotate freely. These results concern the linear response of a periodic truss with fixed cell vectors for the fluctuation problem. The solid has Young's modulus one. Each bar has unit depth, length `L`, width `t` and unit direction `n`. Each periodic bar counts once.

Write `v = tL/V` for the contribution of a bar to the centreline density `r = Σv`, with cell area `V`. The union of finite rectangles has area fraction `ρ`. All four theorems use `r`. The finite frame calculations in [the audit](AUDIT_FINDINGS.md) use both densities.

## Theorem 1. Affine equilibrium

Suppose each incident bar has an opposite partner on its line, with the same width. Infinite straight lines of constant width satisfy this condition. For any small strain ε, the displacement `u(x) = εx` puts each bar in axial strain `a = nᵀεn`. Opposite directions give the same strain. Their joint forces `ta n` and `−ta n` cancel, independently of length.

Let B map periodic displacements to bar strains. For a fluctuation u write `d = Bu`. Nodal balance gives `Bᵀ diag(v) a = 0` because the length in v cancels the strain denominator. The change in twice the energy density is

```text
Σ v [(a+d)² - a²] = 2 Σ v a d + Σ v d² = Σ v d² ≥ 0.
```

Thus the affine field minimises the energy. A zero mode may make the displacement nonunique. The minimum energy still determines the stiffness.

### Corollary 1a. Redistribution along parallel lines

Taking the quadratic coefficients gives `C_ijkl = Σ v n_i n_j n_k n_l`. Dividing each direction's share between two sets of complete lines in the ratio `1:w` leaves this sum unchanged for every `w ≥ 0`. This comparison holds the total material in each direction fixed. Adding bars at fixed original width increases r.

### Corollary 1b. Equal shares

The three axes at 0°, 60° and 120° each receive `r/3`. Opposite signs of the inclined x components cancel the odd moments. The even moments follow from the squared x components `1, 1/4, 1/4` and squared y components `0, 3/4, 3/4`.

```text
C1111 = (r/3)(1 + 1/16 + 1/16) = 3r/8
C2222 = (r/3)(0 + 9/16 + 9/16) = 3r/8
C1122 = C1212 = (r/3)(0 + 3/16 + 3/16) = r/8
```

For positive r and free lateral contraction, `ν = C1122/C2222 = 1/3` and `E = C1111 − C1122²/C2222 = r/3`. The triangular, kagome and line-braced families meet these assumptions. The hexagonal honeycomb fails the opposite-pair condition.

## Theorem 2. Rotational bound

For an isotropic periodic pin truss, `E ≤ r/3`. Measure E by minimising twice the energy density at unit longitudinal strain. This convention also allows a zero modulus. For each loading axis e, the affine field with transverse strain `−1/3` and zero shear is admissible. Its bar strain is `(4(e·n)² − 1)/3`.

For any unit bar direction `n = (x,y)`, define `P(z) = ((4z² − 1)/3)²`. Substitution of `y² = 1 − x²` gives

```text
P(x) + P((x + √3 y)/2) + P((x − √3 y)/2) = 1.
```

These three axes average the fourth moment exactly. Summing the three trial inequalities gives `3E ≤ Σv` because isotropy gives the same E in all three experiments. An anisotropic parallel bundle loaded along its bars can instead attain `E = r`.

At the same scalar density `0 < r ≤ 1`, one has `r/3 < r/(3−2r)`. This scalar comparison does not identify the physical area of a finite joint. The continuum Hashin-Shtrikman comparison requires the union fraction ρ and a separate material model.

## Theorem 3. Maxwell-Calladine identity

With j joints and b bars, B has b rows and 2j columns. A zero mode belongs to the kernel of B, a self-stress to the kernel of its transpose. Writing k for their common rank gives `m = 2j − k`, `s = b − k` and `b − 2j = s − m`.

Both translations count. The fixed periodic cell excludes cell strain and global rotation. Positive row scaling preserves rank. At zero brace weight the missing bars and the unused joint must be removed before counting. The [rank table](audit_receipt.json) covers the specified cells at zero wave vector.

## Theorem 4. Residual stiffness

In the braced kagome cell, six bars have width t and six have width wt. All have equal length. Removing the latter leaves the original straight kagome lines with centreline density `r/(1+w)`. Corollary 1b gives the residual modulus `r/[3(1+w)]`. For `w = 1/10` the lost fraction is `1/11`.

If any passive braces remain, every trial displacement costs at least the minimum energy of the intact backbone. This proves the same lower bound for partial brace loss, even if the surviving braces break isotropy. A cut backbone, plastic strain or a changed reference configuration invalidates that argument.

## Lean coverage

[The module](lean/LatticeMetamaterials.lean) proves the following algebraic steps. The geometry, data and numerical solvers are outside the Lean kernel.

| Result | Declarations |
|---|---|
| Forces and minimum energy | `affine_node_balance`, `affine_minimum`, `equilibrium_minimizes` |
| Direction shares and moduli | `bracing_invariance`, `equal_share_moduli` |
| Trials and bounds | `rotation_sum`, `rotational_upper_bound`, `relaxed_pin_bound`, `truss_below_hs` |
| Rational matrix ranks | `rank_independent_of_weight`, `nullity`, `maxwell_calladine` |
| Surviving material | `stiffness_after_brace_loss`, `residual_lower_bound` |

The variational proof assumes that E is the relaxed isotropic modulus. The residual inequality assumes the backbone minimum and nonnegative extra energy. The local balance proof takes opposite pairs as input. Lean proves the rank identity for arbitrary rational matrices. Python constructs and reduces the particular matrices.

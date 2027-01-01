# Lean Buckmaster audit receipt

Overall: **FAIL**

| Package | Verdict |
| --- | --- |
| `aligned_rns/` | **PASS** |
| `signed_tree_index/` | **FAIL** |

Auditor: `lean-buckmaster-auditor`
Toolchain: Lean `4.37.1` (`6be762c4573d467cf3159beda61a8e74cc269a36`, Release)
Date: 2027-01-01

K-06: `host_resource_guard.py --pool lean --exec`, `cd` into an isolated `ISODIR`, `leanchecker --help` never called.

## aligned_rns — PASS

`aligned_rns/AlignedRnsSoundness.lean`

- sha256 `c1e80f794bd6dbf6b2d609edd8ceed9a38de0488a493f04b5233ba51d02f302b`
- 1048 lines, **71 theorems**, 0 lemmas
- `import Init` only
- `sorry` 0, `axiom` 0, `admit` 0, `native_decide` 0, `Mathlib` 0

`lean -o "$ISODIR/AlignedRnsSoundness.olean" AlignedRnsSoundness.lean` exited 0.
`LEAN_PATH="$ISODIR" leanchecker --fresh AlignedRnsSoundness` exited 0 with empty stdout.

`#print axioms` (probe imported the olean; `AXIOM_OK`):

```
'AlignedRns.crt_recovers' depends on axioms: [propext, Classical.choice, Quot.sound]
'AlignedRns.dot_crt_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'AlignedRns.exact_eq_aligned_mul_add_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'AlignedRns.tailSum_le_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'AlignedRns.tailSum_le_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'AlignedRns.aligned_rns_sign_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'AlignedRns.sign_preserved_of_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'AlignedRns.gauss_channel_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'AlignedRns.gauss_left_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'AlignedRns.gauss_right_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'AlignedRns.quat_hom_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'AlignedRns.quat_hom_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'AlignedRns.quat_images_noncommute' depends on axioms: [propext, Classical.choice, Quot.sound]
'AlignedRns.centered_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'AlignedRns.example_crt_negative_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'AlignedRns.example_dyadic_decomposition' does not depend on any axioms
```

Every printed set is inside `{propext, Classical.choice, Quot.sound}`.

Statements read on this pass. `crt_recovers` returns `S` from `S % pᵢ` when `2 * |S| < ∏ pᵢ`. `dot_crt_exact` is the `List (Int × Int)` accumulation under `2 * n * A * B < P`. `exact_eq_aligned_mul_add_tail` is `exactSum = alignedSum * 2^((anchor - emin).toNat) + tailSum`. `tailSum_le_count` is `|tail| ≤ K * (quantum - 1)`. `tailSum_le_sharp` is the shift-count bound. `aligned_rns_sign_certificate` is the sign test `|alignedSum| > K`. `quat_hom_add` and `quat_hom_mul` preserve addition and noncommutative multiplication in `M_2` when `x² + y² + 1 ≡ 0`. `quat_images_noncommute` derives `p ∣ 2` from the `ij` / `ji` images and contradicts `p > 2`. `example_crt_negative_boundary` is `crt (residuePairs (-52) [3, 5, 7]) = -52` by `crt_recovers`. No statement is `h → h`. No hypothesis is an impossible premise used as the whole theorem.

`aligned_rns/verify_aligned_rns.py` sha256 `dae45b22e674667bc2a824b499663b13ae0b04b49ceab77b6f9fcf30abf5dfc2`. Bare `assert`: 0. Checks go through `if not cond: raise AssertionError(...)`.

R4 stdout sha256, identical on all three modes, exit 0, empty stderr:

`9980079e80474e6fdacfa15e50bf6d7071969d2794300f447e69b2c814185af9`

```
python3 -I -B
python3 -I -O -B
python3 -I -B -W error
```

Stdout:

```
aligned_rns_verify
odd_primes=53
gauss_primes=24
spread=-1000:500
float64_swallows=1
dyadic_witness=50:6
dot=-1004073745901
crt_boundary=-52
PASS
```

The run covers `2^(-1000)` beside `2^500`, the dyadic witness `50 = 6 * 8 + 2`, the centered boundary `-52` modulo `105`, and quaternion splitting on all 53 odd primes `p ≤ 251`, with the Gaussian round-trip on the 24 primes `p ≡ 1 (mod 4)`.

Theorem names (71): `natProd_pos`, `gcd_natProd_of_coprimeToAll`, `nat_mul_dvd_of_coprime`, `int_mul_dvd_of_coprime`, `mem_dvd_natProd`, `prod_dvd_of_pairwise`, `sub_natAbs_lt_of_centered_pair`, `centered_unique`, `centered_in_bmod_range`, `bmod_eq_self_of_centered`, `bmod_eq_of_emod_eq`, `emod_eq_of_dvd_sub`, `crtRaw_emod_mod`, `crtRaw_emod_prod`, `moduliOf_residuePairs`, `bmod_emod_factor_left`, `bmod_emod_factor_right`, `crt_agrees`, `crt_channel`, `crt_recovers`, `natAbs_dot_le`, `dot_emod_eq_dotMod`, `dotResiduePairs_eq`, `dot_two_mul_lt_of_capacity`, `dot_crt_exact`, `two_pow_pos`, `one_le_two_pow`, `pow2_pos`, `natAbs_two`, `natAbs_two_pow`, `toNat_sub_split`, `quantum_pos`, `tmod_eq_zero_of_dvd`, `scaled_split`, `exact_eq_aligned_mul_add_tail`, `tmod_natAbs_le_pred`, `scaled_shift_mul`, `quantum_dvd_scaled_of_anchor_le`, `tail_zero_of_anchor_le`, `retained_eq_shift_of_anchor_le`, `sharp_tail_le`, `tailSum_le_count`, `tailSum_le_sharp`, `exp_shift_le_window`, `alignedTerm_natAbs_le`, `alignedSum_natAbs_le`, `sign_preserved_of_tail_lt`, `sign_preserved_of_count`, `sign_preserved_of_sharp`, `aligned_two_mul_lt`, `aligned_rns_sign_certificate`, `gauss_mul_defect`, `gauss_channel_mul`, `gauss_norm_split`, `two_mul_half_odd`, `two_inv_emod`, `neg_square_root_inv`, `gauss_roundtrip_poly`, `gauss_right_poly`, `gauss_left_inverse`, `gauss_right_inverse`, `quat_hom_add`, `quat_mat_mul_defect`, `quat_hom_mul`, `quat_ij`, `quat_ji`, `quat_ij_ne_ji`, `quat_images_noncommute`, `example_dyadic_decomposition`, `example_crt_negative_boundary`, `example_sign_dominates_tail`.

## signed_tree_index — FAIL

`signed_tree_index/SignedTreeInertia.lean`

- sha256 `703136b9bad75ea5a219f858c0902a97fd467e990633f476619ffd4c76a7d538`
- 1198 lines, **100 theorems** declared, 0 lemmas
- `import Init` only
- `sorry` 0, `axiom` 0, `admit` 0, `native_decide` 0, `Mathlib` 0

`lean -o` exited 1. `leanchecker --fresh` was skipped. `#print axioms` was skipped.

The statements of the crown theorems are the right ones, and none is `h → h`:

- `complete_square`, `congruence_shear_scalar`, `block_schur_split`, `hyperbolic_split`, `bin_split_pivot` are the scalar and 2×2 Schur identities.
- `exists_kernel` is the nonzero rational kernel when `rows.length < n`.
- `qTree_eq_sumSq` is the elimination-tree decomposition into weighted squares.
- `inertia_covers` is `nPos + nNeg = n` on a tree of nonzero pivots.
- `not_strict_pos_of_excess` is the pigeonhole: a linear image wider than the positive-form list cannot be strictly positive on every nonzero coefficient.
- `neg_index_le_defect` is the defect bound: coercivity `δ * sqNorm ≤ Q` on the kernel of `b` constraints, plus `-(δ * sqNorm x) < E x`, blocks every generator family of size `> b` from being strictly negative for `Q + E`.
- `diag_coercive_on_complement` and `diag_shift_preserves_plane` are the concrete floor `δ = 2` on the complement of the negative pivot.
- `hyp_inertia`, `tri_inertia`, `branch_inertia`, `diag_inertia` are the indefinite witnesses `(1,1)`, `(2,1)`, `(1,2)`, `(2,1)`.

Those proofs do not all close, so the module is unproved.

Elaborator errors:

| Line | Declaration | Failure |
| --- | --- | --- |
| 885 | `qTree_eq_sumSq` | `simp only [ha, dite_true]` makes no progress. `ha : a ≠ 0` is not a simp rule. Use `dif_pos ha`. |
| 890 | `qTree_eq_sumSq` | after `a = 0` the goal is `0 + 2*b*x*y + c*y*y = …`. `hyperbolic_split` starts at `2*b*x*y + c*y*y`. Clear the `0 +` with `Rat.zero_add`. |
| 909 | `inertia_covers` | negative branch `h : p < 0` is passed to a lemma that needs `0 < p`. `rat_not_neg_of_nonneg (Rat.le_of_lt h)` is the positive-pivot lemma. Use `Rat.not_lt.mpr (Rat.le_of_lt h)` to get `¬ 0 < p`. |
| 927, 928 | `inertia_covers` | grow goals `1 + nPos rest + nNeg rest = n + 1` and `nPos rest + (1 + nNeg rest) = n + 1`. `simp` drops `ih`. `rw [ih]; omega`. |
| 970 | `evalForms_zero_of_vanish` | goal left as `0 + 0 = 0`. Close with `Rat.zero_add`. |
| 1009 | `dot_lincomb` | nil case goal `dot form (zeros n) = 0`. `dot_zeros_left` has the zeros on the left. Use `dot_zeros_right`, or `rw [dot_comm]`. |
| 1024 | `dot_lincomb` | final `grind` fails on the cons branch. Commute `c * dot form g` with `Rat.mul_comm` and finish by `simp` / `rfl`. |
| 1079 | `weighted_floor` | nil branch: `simp` already closed the goal, then `exact Rat.le_refl` has no goal. Delete one of the two tactics. |
| 1091 | `weighted_floor` | `rat_sq_ge_of_le` proves `δ * (y * y) ≤ w * (y * y)`. `weightedSq` is associated as `w * y * y`. Rewrite with `Rat.mul_assoc` before `rat_add_le_add`. |
| 1105 | `perturb_keeps_neg` | `(Rat.le_iff_sub_nonneg q (-(δ * nrm))).mp hq` has type `0 ≤ -(δ * nrm) - q`. The have asks for `q - -(δ * nrm) ≤ 0`. Match the lemma's type, then rewrite to `q + δ * nrm ≤ 0`. |
| 1144 | `neg_index_le_defect` | zero-vector case simplifies to `0 + 0 < 0` and stops. `simp [Rat.zero_add] at hlt` and `Rat.lt_irrefl`. |
| 1155 | `hypLeaf` | `decide` does not reduce `(0 : Rat) * 0 - 1 * 1 ≠ 0`. |
| 1158 | `triTree` | `decide` does not reduce `(0 : Rat) * 1 - 1 * 1 ≠ 0`. |
| 1161 | `branchTree` | `decide` does not reduce `(-2) * (-2) - (-1) * (-1) ≠ 0`. |
| 1174 | `branch_inertia` | `decide` stuck at `(nPos branchTree).beq 1`. Negative `Rat` pivots do not kernel-reduce. |
| 1181 | `tri_split_at_basis` | `decide` stuck on `qTree` / `Rat.add`. |
| 1185 | `branch_value` | `decide` stuck on `qTree branchTree [1,1,1]`. |

`decide` on concrete `Rat` products is the wrong closer. `native_decide` stays banned. Discharge the determinant side conditions and the numeric tree witnesses with `grind`, or with `simp` down to a `Nat`/`Int` fact that `decide` can reduce.

`not_strict_pos_of_excess` has no local error and calls `dot_lincomb`, so it stays blocked on line 1024. `perturb_keeps_pos` has no local error. `inertia_additive_grow` is the definition of `nPos`/`nNeg` on `grow`, unfolded by `simp`. It can stay as a lemma.

### R4 for the tree verifier — pass on the script, not a module pass

`signed_tree_index/verify_signed_tree_inertia.py` sha256 `16f52f0c7bb428dcd18fb7bf63a0eb6c9f0b86d44ff1e17caf45b8352345d9a2`. Bare `assert`: 0.

R4 stdout sha256, identical on `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, exit 0, empty stderr:

`e1ec407b048e57de307774713929a353659d95ea73f602baed0663dd0bf9ba75`

Stdout: `PASS checks=175 sha256=f8d24f2cb6a059152008c484bb5f26af7d92da1a5561d75763e9ef9a08492e90`

The script checks scalar and 2×2 Schur splitting, two pivot orders, signed-square reconstruction, the indefinite tridiagonal and branched examples, and the shift margin on `diag(2, 3, -4)`. That is 3/3 for the companion. The Lean module still fails.

Theorem names (100): `dot_nil_left`, `dot_nil_right`, `dot_cons`, `dot_comm`, `zeros_length`, `dot_zeros_left`, `rat_sq_nonneg`, `rat_trichotomy`, `rat_pos_of_ne_of_nonneg`, `rat_neg_of_ne_of_nonpos`, `complete_square`, `congruence_shear_scalar`, `block_schur_split`, `hyperbolic_split`, `bin_split_pivot`, `rat_eq_neg_of_add_eq_zero`, `rat_add_eq_zero_of_nonneg`, `rat_mul_self_eq_zero`, `rat_add_pos_of_pos_of_nonneg`, `rat_lt_of_lt_of_le`, `rat_lt_of_le_of_lt`, `rat_lt_trans`, `rat_two_pos`, `div_pos_of_pos_of_pos`, `rat_inv_neg_of_neg`, `div_neg_of_pos_of_neg`, `div_neg_of_neg_of_pos`, `div_two_pos`, `div_two_neg`, `neg_div_two_pos_of_neg`, `neg_div_two_neg_of_pos`, `schur_ne_zero`, `offdiag_ne_zero_of_zero_pivot`, `half_ne_zero`, `neg_half_ne_zero`, `vsmul_length`, `vadd_length`, `vsub_length`, `dot_vsmul_left`, `dot_vsmul_right`, `dot_vadd_right`, `dot_vsub_right`, `sqNorm_nil`, `sqNorm_cons`, `sqNorm_nonneg`, `sqNorm_eq_zero_iff`, `allZero_nil`, `allZero_cons_iff`, `allZero_iff`, `allZero_eq_false_iff`, `dot_of_all_zero`, `nonzero_iff`, `sqNorm_eq_zero_of_allZero`, `nonzero_of_sqNorm_ne`, `sqNorm_ne_of_nonzero`, `nonzero_cons_of_tail`, `nonzero_one_zeros`, `dot_zeros_right`, `cons_length_succ`, `moveToFront_length`, `moveFromFront_length`, `moveFromFront_moveToFront`, `dot_moveToFront`, `headD_moveToFront`, `exists_pivot_index`, `elimTail_length`, `pivot_row_cleared`, `other_row_cleared`, `moveToFront_moveFromFront`, `elimMoved_length`, `sqNorm_pos_of_nonzero`, `rat_not_neg_of_nonneg`, `eq_zeros_of_allZero`, `exists_kernel`, `pivot_pos_or_neg`, `pivot_not_both`, `qTree_eq_sumSq`, `inertia_additive_grow`, `inertia_covers`, `dot_pad0`, `dot_completed_form`, `evalForms_nonneg_of_pos`, `evalForms_zero_of_vanish`, `lincomb_length`, `dot_lincomb`, `not_strict_pos_of_excess`, `rat_add_le_add`, `rat_sq_ge_of_le`, `weighted_floor`, `perturb_keeps_pos`, `perturb_keeps_neg`, `neg_index_le_defect`, `hyp_inertia`, `tri_inertia`, `branch_inertia`, `diag_inertia`, `tri_split_at_basis`, `branch_value`, `diag_coercive_on_complement`, `diag_shift_preserves_plane`.

## Re-audit gate

`aligned_rns/` is closed. A later overall **PASS** needs `SignedTreeInertia.lean` to reach `lean -o` exit 0 and `leanchecker --fresh` exit 0 on the bytes then on disk, with `#print axioms` on `exists_kernel`, `qTree_eq_sumSq`, `block_schur_split`, `inertia_covers`, `not_strict_pos_of_excess`, `neg_index_le_defect`, and `diag_shift_preserves_plane` each inside `{propext, Quot.sound, Classical.choice}` or empty.

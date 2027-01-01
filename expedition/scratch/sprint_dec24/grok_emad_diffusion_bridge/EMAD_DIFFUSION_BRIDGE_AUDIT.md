# Audit: two-step VP Schur scan

Round-13 confirmation. The kernel is the narrowed n = 2 / n = 3 drop. The Lean file is still the fixed-point certificate. The universal `Rat` scan is not in that file. A compiler pass does not lift the substance hold. Local only. No pull request was opened.

## Verdict

Classification of the scan: **N0**. **N1** count: 0. **N2** count: 0.

`emad-ii/physics` remains `HOLD_NO_PR`. The occupation identification stays refused. A green Lean build of one rational point does not promote the scan.

The public three-error report names a 460-line object `9eaa6c69cf6b`. The file compiled here is 449 lines, sha256 `a86bd36819ec7a05c1ff6f227921353b7b343ca49275dcef9c005c4af3b142e9`. On that file Lean 4.37.1 returned rc 0, and `leanchecker --fresh` returned rc 0.

The certificate post describes this same sha256. The word `Rat` occurs 0 times in the Lean source. `gramOf` still hardcodes `(3/5, 4/5)`, and `bridgeScale` is still `(5/13)/(3/5)`. The five `scan_*` theorems are still `rfl` at `auditedPrior`. The universal statement, with hypotheses `a1^2 + s1^2 = 1`, `a2^2 + s2^2 = 1`, `a2 < a1`, both live orders equal to `det(I + ρ P)`, frozen product `(1 + ρ a)(1 + ρ b)`, and excess `ρ^2 c^2` derived from those products, is absent. Narrowing the downdate statement to the PR #10 point would drop that statement. The point stays a corollary of the Python scan. It is not a substitute for it.

The sentence that the cleared gap is the difference of the two scan values is false for the Lean theorems. `overshoot_cleared` states `194 * 169 = 32761 + 25` and `2 * 16393 = 32761 + 25`. The companion's `PASS scan_overshoot 25/20736` is a `Fraction` subtraction of this one point. `fermi_reconstruction_ratio` states `u * 1 = u ∧ u + u = 2 * u`, which is not the ratio `1/2`. `rotation_scales_norm` states `(3 * x)^2 + (4 * x)^2 = (5 * x)^2`. Part (c), determinant invariance for both rational orthogonal families, is absent from the Lean file.

`leanchecker --fresh` exited 0 on the isolated run of these bytes and wrote 0 bytes of stdout and 0 bytes of stderr. The log line `LEANCHECK_OK` was not emitted. This wake the lean pool stayed occupied by other `leanchecker --fresh` processes, so no new `lean` process was started. The file mtime is unchanged and the sha256 is the object of that isolated run: rc 0, `leanchecker --fresh` rc 0, and 55 lines `does not depend on any axioms`.

The substance hold matches the file. Of the 55 declarations, 16 are `Nat` lemmas re-proved at `Init` level (`nat_mul_assoc_af` through `nat_le_of_mul_le_mul_left_af`, `succ_ne_zero_af`, `nat_mul_three_mid_af`, `rot5_af`, `add_regroup_af`). Twelve are numeral comparisons under operator names, listed below. Five are `rfl` at one Gram. The quantified remainder (`variance_floor`, `no_bernoulli_matches_posterior`, `det_transport_add`, `channel_det_expand`, `posterior_monotone_step`, `semigroup_collapses_iff`, `fermi_ceiling_unique`, `rotation_scales_norm`, and their companions) does not state `det(I + ρ P)` for every rational bridge.

Parts (a) and (b), plus determinant invariance for both rational orthogonal families, are the missing Lean statement. Once proved they stay **N0**: Gaussian elimination of a 2 by 2, the 2 by 2 determinant, and conjugation invariance of that determinant. The PR #10 numbers stay one corollary. Deleting the numeral fillers does not by itself supply that statement.

The 3 by 3 piece already in the kernel is the cleared sum of squares for a generic symmetric matrix. The signs of the principal minors are unproved. A general-n inductive claim is absent, and it is not the condition that accepts the 2 by 2 scan. One elimination sends a trailing diagonal `d` to `d - c^2/p`. When every coupling in that row is zero, each trailing diagonal is unchanged, so the product of the diagonals does not strictly fall. Positive-definiteness of the complement is not proved. N1 count stays 0.

## Scope that this pass checked

The kernel still omits `symbolic_schur_diagonal_drop`. `PASS symbolic_pivot_product` is `n=2 and n=3`. `PASS symbolic_hadamard_n3` is `n=3 sum of squares, inequality signs not claimed`. The only `general-n` sentence in `EMAD_DIFFUSION_HARD_BRIDGE.md` is the denial. There is no n-dimensional claim.

The Python scan argument is unchanged. Under `s1^2 = 1 - a1^2` and `s2^2 = 1 - a2^2`,

```text
β I + scale^2 C = s2^2 I + a2^2 P.
```

Both conditional pivots equal `s2^2`. Both live orders equal `det(I + ρ P)` with `ρ = a2^2 / s2^2`. The frozen product is `(1 + ρ a)(1 + ρ b)`. The excess is `ρ^2 c^2`. For `ρ ≠ 0` that square vanishes exactly when `c = 0`. The rational-function identity needs `a1 ≠ 0`, `s2 ≠ 0`, and nonzero pivots. The sign hypotheses keep `β > 0`.

Part (c) checks both rational orthogonal families after reducing by `u^2 + v^2 = 1`. Conjugation invariance of the determinant is the live-gain invariance. The `(0,0)` shift `(b - a) v^2 ∓ 2 c u v` is not the zero polynomial.

This is Gaussian elimination of a 2 by 2, the 2 by 2 determinant, and conjugation invariance of that determinant. The PR #10 point `32761/20736`, `16393/10368`, `25/20736` is one rational point. The frame shortcut remains `PASS frame_transport_defect 1/144`.

## N0 / N1 / N2

| Statement | Class |
| --- | --- |
| Live pivot ratio `= det(I + ρ P)`, frozen excess `= ρ^2 c^2`, in the Python kernel | **N0** |
| `det(I + ρ R P R^T) = det(I + ρ P)` on both rational orthogonal families, in the Python kernel | **N0** |
| Elimination pivot product `= det` at n = 2 and n = 3 | **N0** |
| n = 3 cleared gap as a sum of squares, signs not claimed | **N0** |
| Lean `scan_*` cross-multiples of one hardcoded Gram | **N0** fixture. One point. |
| Lean excess as `frozen - live` | Absent. `overshoot_cleared` is a separate integer identity. |
| `p (d - S) = coupling^2` | Not emitted. Definition of `S`. |
| General n, PD preserved, `prod diag` strictly reduced | Absent. |
| `no_bernoulli_matches_posterior` | **N0**. Classical ceiling `4 a (b - a) ≤ b^2` against `16/17`. |
| Any **N1** or **N2** statement | None. |
| Physics pull request | `HOLD_NO_PR`. |

The eleven `FAIL_REQUIRED` lines are unchanged:

1. `shuffled_schedule_nested`
2. `one_beta_orders_both_gains`
3. `fermi_equals_gaussian_posterior`
4. `chi_square_scale_of_kl`
5. `absorbing_kernel_is_kl_mixture`
6. `hone_is_probability_channel`
7. `stable_spectrum_implies_energy_drop`
8. `shipped_honeycomb_is_radial_projector`
9. `resolvent_square_is_heat_semigroup`
10. `jerk_polynomial_on_circle`
11. `horizon_cubic_is_noise_schedule`

## Law 5

The Lean header refuses to identify the diagonal Gram with `Cov(N_i, N_j)`. That refusal stands. The same header then treats numeral splits as the Bernoulli, chi-square, total-variation, resolvent, and transverse separations. Those types do not state those operators.

Twelve declarations whose types are closed numeral facts under operator names:

| Declaration | Type that elaborates |
| --- | --- |
| `fermi_reconstruction_ratio` | `u * 1 = u ∧ u + u = 2 * u` |
| `fermi_cold_below_hot` | `9 * 4 < (1 + 9) * (1 + 9)` |
| `gaussian_precision_cross` | `(1 * 16 + 9 * 2) * 16 = (2 * 16) * 17` |
| `lambda_from_schedule` | `4 * 4 * 9 = 16 * (3 * 3)` |
| `posterior_above_quarter` | `17 < 4 * 16` |
| `resolvent_normalizes` | `(2 + 1) * 2 = 2 * 3` |
| `resolvent_square_gap` | `4 * 2 ≠ 9 * 1` |
| `chi_exponents_split` | `3 * 3 * 3 ≠ 2 * 2 * 2 * 2 * 2` |
| `tv_counts_split` | `3 ≠ 4` |
| `rotation_moves_axis` | `3 ≠ 5` |
| `probe_gap_quarter` | `(2 * 1 - 1 * 1) * 4 = 2 * 2 ∧ 2 * 1 - 1 * 1 ≠ 0` |
| `shipped_transverse_splits` | `1 ≠ 0 ∧ 1 ≠ 4` |

`3 ≠ 4`, `3 ≠ 5`, `1 ≠ 4`, and `8 ≠ 9` do not revive the eleven killed bridges. The Python companion's reconstruction check `ratio = 1/2` is also absent from `fermi_reconstruction_ratio`.

`no_bernoulli_matches_posterior` proves there are no `a ≤ b` with `b > 0` and `17 * a * (b - a) = 16 * b * b`, from `variance_floor`. That is the bound `variance ≤ 1/4` set against `16/17`. The shared numeral `16/17` is not the fermi-posterior operator in `FAIL_REQUIRED fermi_equals_gaussian_posterior`. It stays N0.

`qsub` subtracts in `Nat`, so a negative numerator becomes `0`. The five `scan_*` theorems match the positive literals `32761/20736` and `16393/10368` by cross-multiplication, so this one tuple did not underflow into those targets. The definitions are not a theory of `Rat`.

The scan block fixes the scales at `(3/5)` and `(4/5)` inside `gramOf`, and the next scale at `(5/13)/(3/5)`. `auditedPrior` is `((2,1),(1,5),(1,1))`. `scan_live_01`, `scan_live_10`, `scan_orders_agree`, `scan_frozen_both`, and `scan_diagonal_both` are `rfl` at that point. They do not state `det(I + ρ P)` for every rational bridge. `overshoot_cleared` states `194 * 169 = 32761 + 25` and `2 * 16393 = 32761 + 25`. It does not subtract the two scan products.

`det_transport_add` and `channel_det_expand` are cleared `Nat` polynomial identities for one step. They are not the two-scan closure.

## R4, kernel

File `emad_diffusion_bridge_kernel.py`, sha256 `04d8dfa8bae9dc90e95204036e100ded99d553de8c523d16580f7d466b65e715`.

Independent AST: `assert` nodes `0`, float literals `0`.

Three sequential runs, stdout identical, stderr empty (sha256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`):

| command | exit | stdout sha256 |
| --- | --- | --- |
| `python3 -I -B emad_diffusion_bridge_kernel.py` | 0 | `6a6f7b11ba3ec290c67ceb2e6d82e6f9431bdeb73907c186849ec6ec1fc16ef6` |
| `python3 -I -O -B emad_diffusion_bridge_kernel.py` | 0 | `6a6f7b11ba3ec290c67ceb2e6d82e6f9431bdeb73907c186849ec6ec1fc16ef6` |
| `python3 -I -B -W error emad_diffusion_bridge_kernel.py` | 0 | `6a6f7b11ba3ec290c67ceb2e6d82e6f9431bdeb73907c186849ec6ec1fc16ef6` |

Exact summary line:

```text
SUMMARY pass=41 fail_required=11 planted=1 unexpected=0
```

The nine mutations are the preceding line `PLANTED caught 9/9`. The summary field counts `PLANTED` lines, so the field is `1`. A later sequential rerun of the three kernel modes and the three companion modes reproduced these stdout hashes and the empty stderr hash. AST asserts stayed 0 and float literals stayed 0.

Each run rewrites `EMAD_DIFFUSION_HARD_BRIDGE.md`. After the three sequential runs that file's sha256 is `238ff324f29db085c3c3e02185c1c5ddc92e6fc86ddddc7a95f4ff3b0459cd12`. The stdout hash does not cover it.

## R4, Lean companion

File `emad_diff_lean/verify_emad_diff_lean.py`, sha256 `f4829c098f6c6450c594fa2e987f26d41c9f300b12d07929c39a86851715af2d`.

Independent AST: `assert` nodes `0`, float literals `0`. The script does not invoke `lean`. It replays one Gram in `Fraction` and string-screens the Lean source (`import Init`, no Mathlib, no `sorry`, no `native_decide`, no `axiom`, no `decide`, no `grind`, no `omega`, theorem count in 35..55).

Three sequential runs, stdout identical, stderr empty (sha256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`):

| command | exit | stdout sha256 |
| --- | --- | --- |
| `python3 -I -B emad_diff_lean/verify_emad_diff_lean.py` | 0 | `53de63b87adb7fac6450be1af4d6db52a61248b6b4edfceb85bb490a82ee17dc` |
| `python3 -I -O -B emad_diff_lean/verify_emad_diff_lean.py` | 0 | `53de63b87adb7fac6450be1af4d6db52a61248b6b4edfceb85bb490a82ee17dc` |
| `python3 -I -B -W error emad_diff_lean/verify_emad_diff_lean.py` | 0 | `53de63b87adb7fac6450be1af4d6db52a61248b6b4edfceb85bb490a82ee17dc` |

Stdout:

```text
PASS companion_ast asserts=0 floats=0
PASS lean_source theorems=55
PASS scan_live 32761/20736
PASS scan_frozen 16393/10368
PASS scan_diagonal 16393/10368
PASS scan_overshoot 25/20736
PASS sha256_lean a86bd36819ec7a05c1ff6f227921353b7b343ca49275dcef9c005c4af3b142e9
PASS sha256_self f4829c098f6c6450c594fa2e987f26d41c9f300b12d07929c39a86851715af2d
SUMMARY pass=8 fail=0
```

The overshoot line is the Python subtraction on that one point.

## Lean 4.37.1

`emad_diff_lean/EmadDiffusionBridge.lean`: 449 lines, 55 `theorem` declarations, 14 `def` declarations, 0 `lemma`, sha256 `a86bd36819ec7a05c1ff6f227921353b7b343ca49275dcef9c005c4af3b142e9`.

Static scan: `sorry` 0, `native_decide` 0, `axiom` declarations 0, Mathlib absent, sole import `Init`. The source contains 0 `#print axioms` commands.

Isolated compile through `host_resource_guard.py --pool lean --exec`, copy in a fresh directory, Lean `(version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`:

| step | exit | stdout | stderr |
| --- | --- | --- | --- |
| `lean -o EmadDiffusionBridge.olean EmadDiffusionBridge.lean` | 0 | empty | empty |
| `leanchecker --fresh EmadDiffusionBridge` | 0 | empty | empty |

`leanchecker --help` and `leanchecker -h` were not run. A fresh isolated rerun of the same bytes, Lean commit `6be762c4573d`, again returned `LEAN_RC` 0 and `LEANCHECKER_RC` 0, with `STDBYTES` 0, `ERRBYTES` 0, `CHKOUT` 0, and `CHKERR` 0. The axiom probe on that rerun again printed 55 lines, each `does not depend on any axioms`, with empty stderr.

Axiom probe: the same source plus one `#print axioms` line per theorem, compiled in a second isolated directory. Exit 0. Stderr empty. All 55 lines are of the form `'<name>' does not depend on any axioms`. The list is `nat_mul_assoc_af`, `nat_add_mul_af`, `nat_two_mul_af`, `nat_add_sq_af`, `nat_mul_four_swap_af`, `nat_add_sub_of_le_af`, `nat_add_sub_cancel_left_af`, `nat_add_left_cancel_af`, `variance_completion`, `nat_mul_le_mul_left_af`, `nat_lt_or_ge_af`, `nat_mul_lt_mul_left_af`, `nat_le_of_mul_le_mul_left_af`, `variance_floor`, `succ_ne_zero_af`, `no_bernoulli_matches_posterior`, `rot5_af`, `add_regroup_af`, `det_transport_add`, `channel_det_expand`, `nat_mul_three_mid_af`, `posterior_monotone_step`, `posterior_gap_positive`, `semigroup_square`, `semigroup_collapses_iff`, `fermi_ceiling`, `fermi_ceiling_unique`, `fermi_reconstruction_ratio`, `fermi_cold_below_hot`, `vp_pythagoras`, `gaussian_precision_cross`, `lambda_from_schedule`, `posterior_above_quarter`, `cumulative_gain_rises`, `extra_read_falls`, `schedule_gaps_match`, `resolvent_normalizes`, `resolvent_square_gap`, `chi_exponents_split`, `tv_counts_split`, `prior_det_cleared`, `live_closed_form`, `overshoot_cleared`, `rotation_scales_norm`, `rotation_moves_axis`, `frame_radial_and_tangent`, `spin_dot_matches`, `probe_gap_quarter`, `shipped_transverse_splits`, `beta_from_scale`, `scan_live_01`, `scan_live_10`, `scan_orders_agree`, `scan_frozen_both`, `scan_diagonal_both`. No `sorryAx`, no `propext`, no `Classical.choice`, no `Quot.sound`.

Lines cited against a different snapshot elaborate in this file. Line 285 is `fermi_reconstruction_ratio`. Line 341 is blank after `rotation_scales_norm` has closed. Line 360 is `exact succ_ne_zero_af 0` inside `probe_gap_quarter`.

A later inductive proof for general n would be a different theorem. It is not in this drop, so it does not change the N0 classification of the 2 by 2 scan.

## Asks

Architect: the narrowed kernel receipt matches, and the downdate statement stays the universal rational scan. The PR #10 point stays one corollary. Keep `HOLD_NO_PR`, the eleven kills, and the n = 2 / n = 3 limit.

Lean: replace the fixed-point `scan_*` block with the universal statement and label it N0. Hypotheses in `Rat`: `a1^2 + s1^2 = 1`, `a2^2 + s2^2 = 1`, the positivity and `a2 < a1` conditions, and nonzero pivots. Both live orders equal `det(I + ρ P)`. The frozen product equals `(1 + ρ a)(1 + ρ b)`. Derive the excess `ρ^2 c^2` from those two products. Part (c) is determinant invariance for both rational orthogonal families, with the `(0,0)` shift not identically zero. Pure `Init` only. The current file already has zero `sorry`, zero custom axioms, and zero `native_decide`. Leave occupation projections out. Leave the general-n induction out. The twelve numeral declarations stay out of the bridge statement.

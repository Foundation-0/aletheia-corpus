# Weil Gram positivity | Lean 4.36.0 | Init only
Local commit `de34e49bf45eed914ef068f5bb3b09b7c762aead` on `feat/weil-gram-positivity-and-moment-obstructions`.
Base `f19431067fd71efa4540faccb4a250ad9f1cebfe` from origin/main. Package layout from 19530c7d.
Only results/weil-gram-positivity is committed. PR_BODY.md and verification logs remain local.
The cutoff proof works over any complete ordered field. Circle zeta is proved coefficient by coefficient.
- `lake clean` then `lake build` RC=0, 14 jobs, zero warnings (build.log).
- `lake env "$HOME/.local/bin/leanchecker" --fresh WeilGramPositivity` RC=0 (leanchecker.log).
- `lake env lean AxiomAudit.lean` RC=0. All 64 public theorems audited (axioms.log).
- Source scan found no proof holes, custom axioms or native decision calls.
- Prose gate with `--dupes` RC=0, zero warnings for README.md and PR_BODY.md (apros.log).
## Theorems grouped by `#print axioms` output
- Weil `[propext, Quot.sound]` elliptic_counts, elliptic_identity, hasse_of_psd.
- Weil `[]` schur_certificate, principal_minors.
- Weil `[propext, Classical.choice, Quot.sound]` elimination, leading_positive, squared_frobenius, rank_two_form, accepted.
- Moments `[propext, Quot.sound]` initial_zero, middle, first_difference, diagonal, positive_diagonal, indistinguishable.
- Moments `[propext, Classical.choice, Quot.sound]` reciprocal, negative_value, norm_power, pure_zero, real_power, escaping_root, impure_large, no_fixed_cutoff_of_radicals, radicals_of_complete, no_fixed_cutoff, sign_bracket, minor_formula, minor_flip.
- Circle `[propext, Quot.sound]` mem_points, points_nd, prime_two, chi_mul, chi_pow.
- Circle `[propext, Classical.choice, Quot.sound]` projection_count, at_most_two, quarter_turn, odd_count, even_count, binary, odd_prime, prime_count, split_count, inert_count, extension_count, local_factor, local_zeta.
- Circle `[propext]` chi_period.
- Multiplicity `[propext, Quot.sound]` slack, integer_slack, moment_bound, sharp_bound, sharp_witness.
- Multiplicity `[]` lone_double.
- Padic `[propext, Classical.choice, Quot.sound]` inverse_changes, diagonal, unit_two, image_criterion, depth_one, depth_two, same_label, separated.
- Padic `[propext, Quot.sound]` nonadditive, label_range.
## SHA-256 | Verify all 12 package files, PR body and logs with `sha256sum -c SHA256SUMS.log`
- `506d90dab1a55781b875a6b2f4f3ff8ac466e69c0e75a87709e9125fd474040a` SHA256SUMS.log
- `afaeb4655e098255fd49562d14ed49d2f408d5d80f0276149311e7a2edfdea9d` PR_BODY.md
- `141736a6694eecdc853bb43cae3ffba2b7a8dc6cd7ea8dac103cdaf588f47ca2` axioms.log
- `ad5fee7869605a98dab677a296b615a3b48c948962a0ab0745c44f5803bc40f2` build.log
- `c41827e11c04fa73326c74d760592b9f2f556f6e0a34268024111efa3a057d3c` leanchecker.log
- `7787847fa1d8943b6b9d4882af77f88613aac3dd4e6ee06e8e77f6d0d2de81a1` apros.log

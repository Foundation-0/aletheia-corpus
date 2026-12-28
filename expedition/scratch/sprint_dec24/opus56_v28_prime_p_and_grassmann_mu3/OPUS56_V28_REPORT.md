# OPUS56 V28 Report: Prime-p Mod-p^2 Lifting and Grassmannian Dual-Cover

All Lean 4.37.1 proofs completed, all 4 formerly open 4x4 cells resolved to exact mu = 2,
independent zero-shared-code verification passed, clean PR-ready deliverable assembled.

## Lean Theorems (21 headline, Init-only, zero sorry/admit/axiom/native_decide/unsafe/Mathlib)

Core: `inv_mod_prime`, `prime_dvd_mul`, `prime_two`, `prime_three`, `lift_expand`.
Matrix: `prime_divisible_sum_rank_le` (general prime-p shear-and-peel).
Lift: `extra_terms_flat{1,2,3}_rank_le`, `unrestricted_mod_p2_lift_bound`,
`no_lift_of_mu_gt_p`, `no_unrestricted_mod_p2_lift_R_plus_{1,2}`,
`unrestricted_mod{4,9}_lift_bound`.
Grassmann: `grassmann_dual_cover_implies_mu_ge{,_mode2,_mode3}`,
`grassmann_dual_cover_not_PRankLe`, `dual_annihilates_jac`, `no_mod_p2_lift_of_dual_cover`.

All 21 depend only on `[propext, Classical.choice, Quot.sound]` (prime_two/three: `[propext]`).

## 15/15 4x4 Cell Resolution (all mu = 2)

| Scheme | Mode 1 | Mode 2 | Mode 3 |
|--------|--------|--------|--------|
| f444   | mu=2 (v26) | mu=2 (v26) | **mu=2 NEW** (p1=3, p2=46848) |
| path47 | mu=2 (v26) | **mu=2 NEW** (p1=132/8320, 768/183) | mu=2 (v26) |
| atgl   | mu=2 (v26) | mu=2 (v26) | **mu=2 NEW** (p1=8224, p2=32779) |
| c3     | **mu=2 NEW** (p1=3590/57504, 3598/57512, 3654/57568) | mu=2 (v26) | mu=2 (v26) |
| optf444| mu=2 (v26) | mu=2 (v26) | mu=2 (v26) |

## f445 / optf445 Status

f445 (4x4x5, rank 60): mode 1 cover started (6 rounds) but timed out. OPEN.
optf445 (4x4x5, rank 60): not tested. OPEN. Both rectangular, not in the 15-cell table.

## Law-4 Novelty Tags

- **N2** `prime_divisible_sum_rank_le`: first formalized general prime-p shear-and-peel
  (previously only p=2). Peel uses Bezout inversion modulo arbitrary prime.
- **N2** `unrestricted_mod_p2_lift_bound`: first formalized unrestricted mod-p^2 bound
  for arbitrary prime p, with p=2/p=3 as one-line corollaries.
- **N2** `grassmann_dual_cover_implies_mu_ge` (3 modes): first formalized dual-cover
  soundness linking dual tensor covers to flattening rank lower bounds.
- **N2** 4 formerly open 4x4 cells resolved to mu=2 with explicit weight-2 witnesses.
- **N1** Zero rank-1 dual spectrum (65535 u-vectors per cell, 0 hits): mu=2 witnesses
  require weight >= 2.

## Verification Receipts

- Lean: `lake build --wfail` RC=0. `leanchecker --fresh` RC=0. `#print axioms` only
  `[propext, Classical.choice, Quot.sound]`. Zero forbidden constructs. `packages=[]`.
- Witnesses: 7/7 verified by independent zero-shared-code Python replayer under
  `-I -B`, `-I -O -B`, `-I -B -W error` (identical stdout, exit 0, 0 bare asserts,
  0 ResourceWarnings). Each: flattening rank <= 2, fibers in span(p1,p2), E+b in im J.
- C++: `g++ -O3 -std=c++20 -Wall -Wextra -Werror` RC=0. CodeQL hazards fixed in
  deliverable copy only. Fixed binary identical output to original.
- Deliverable: 35 files, SHA256SUMS 100% OK. Zero binaries/.lake/__pycache__/internal
  IDs//home paths. apros gate: 0/0 PASS.

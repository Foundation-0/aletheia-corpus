# OPUS56 V28 Report: Prime-p Unrestricted Mod-p^2 Lifting and Grassmannian Dual-Cover

## Executive Summary

All Lean 4.37.1 proofs completed, all 4 formerly open 4x4 cells resolved to exact mu = 2,
independent zero-shared-code verification passed on every artifact, and the clean PR-ready
deliverable is assembled.

## Lean 4.37.1 Theorems (21 headline theorems, Init-only, zero sorry/admit/axiom/native_decide/unsafe/Mathlib)

1. `inv_mod_prime` — modular inverse via extended Euclidean algorithm
2. `prime_dvd_mul` — Euclid's lemma over Int
3. `prime_two` — 2 is prime
4. `prime_three` — 3 is prime
5. `lift_expand` — entrywise expansion of lifted decomposition
6. `prime_divisible_sum_rank_le` — general prime-p shear-and-peel division lemma
7. `extra_terms_flat1_rank_le` — mode-1 flattening rank bound for extra terms
8. `extra_terms_flat2_rank_le` — mode-2 flattening rank bound
9. `extra_terms_flat3_rank_le` — mode-3 flattening rank bound
10. `unrestricted_mod_p2_lift_bound` — general prime-p unrestricted mod-p^2 lift bound
11. `no_lift_of_mu_gt_p` — no lift below coset flattening rank
12. `no_unrestricted_mod_p2_lift_R_plus_1` — Delta=1 exclusion
13. `no_unrestricted_mod_p2_lift_R_plus_2` — Delta=2 exclusion
14. `unrestricted_mod4_lift_bound` — p=2 specialization (mod 4)
15. `unrestricted_mod9_lift_bound` — p=3 specialization (mod 9)
16. `grassmann_dual_cover_implies_mu_ge` — dual-cover soundness, mode 1
17. `grassmann_dual_cover_implies_mu_ge_mode2` — mode 2
18. `grassmann_dual_cover_implies_mu_ge_mode3` — mode 3
19. `grassmann_dual_cover_not_PRankLe` — unrestricted rank version
20. `dual_annihilates_jac` — kernel conditions annihilate Jacobian image
21. `no_mod_p2_lift_of_dual_cover` — combined corollary

All 21 theorems depend only on `[propext, Classical.choice, Quot.sound]` (prime_two/prime_three: `[propext]` only).

## 15/15 4x4 Cell Resolution Table (all mu = 2)

| Scheme | Mode 1 | Mode 2 | Mode 3 |
|--------|--------|--------|--------|
| f444   | mu=2 (v26) | mu=2 (v26) | **mu=2 (NEW: p1=3, p2=46848)** |
| path47 | mu=2 (v26) | **mu=2 (NEW: p1=132/8320, 768/183)** | mu=2 (v26) |
| atgl   | mu=2 (v26) | mu=2 (v26) | **mu=2 (NEW: p1=8224, p2=32779)** |
| c3     | **mu=2 (NEW: p1=3590/57504, 3598/57512, 3654/57568)** | mu=2 (v26) | mu=2 (v26) |
| optf444| mu=2 (v26) | mu=2 (v26) | mu=2 (v26) |

All 4 formerly open cells now resolved to exact mu = 2 via weight-2 perturbation witnesses.

## f445 / optf445 Status

- f445 (4x4x5, rank 60): mode 1 round-based cover started (6 rounds completed) but did not
  finish within the 120s cap. Status: OPEN.
- optf445 (4x4x5, rank 60): not tested in this run. Status: OPEN.
- These are 4x4x5 (rectangular) seeds, not part of the 15-cell 4x4x4 table.

## Law-4 Novelty Tags

- **N2** `prime_divisible_sum_rank_le`: first formalized general prime-p shear-and-peel
  division lemma (previously only p=2 in v26). The peel_unit step uses Bezout inversion
  modulo an arbitrary prime, not just parity.
- **N2** `unrestricted_mod_p2_lift_bound`: first formalized unrestricted mod-p^2 lift bound
  for arbitrary prime p, with p=2 and p=3 as one-line corollaries.
- **N2** `grassmann_dual_cover_implies_mu_ge` (3 modes): first formalized Grassmannian
  dual-cover soundness theorem connecting dual tensor covers to flattening rank lower bounds.
- **N2** 4 formerly open 4x4 cells resolved to mu=2: first exact witnesses for f444 m3,
  path47 m2, atgl m3, c3 m1.
- **N1** Zero rank-1 dual spectrum: computational evidence (65535 u-vectors tested per
  scheme/mode, 0 rank-1 duals found) that mu=2 witnesses require weight >= 2.

## Verification Receipts

- Lean: `lake build --wfail` RC=0 (17 jobs). `leanchecker --fresh -v PrimeModP2Lifting` RC=0.
  `#print axioms` on all 21 theorems: only `[propext, Classical.choice, Quot.sound]`.
  Zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`Mathlib`. `packages = []`.
- Witness replay: 7/7 witnesses verified by independent zero-shared-code Python replayer
  under `-I -B`, `-I -O -B`, `-I -B -W error` (identical stdout, exit 0, 0 bare asserts,
  0 ResourceWarnings). Each witness: flattening rank <= 2, fibers in span(p1,p2), E+b in im J.
- C++: `g++ -O3 -std=c++20 -Wall -Wextra -Werror` RC=0. CodeQL hazards fixed in deliverable
  copy only. Fixed binary produces identical output to original for info/pair/wit commands.
- Deliverable: 35 files, SHA256SUMS 100% OK. Zero binaries, zero .lake/, zero __pycache__/,
  zero internal IDs, zero /home/ paths. apros gate: 0/0 PASS.

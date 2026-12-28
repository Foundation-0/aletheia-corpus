# Unrestricted local mod-4 lifts: report (2026-12-27)

Working directory: `scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift`. The V24 directory was only read, never modified. The clean package is in `deliverable/`, with SHA256SUMS manifest hash `726f1a3a6837725dbde43293ea5b2c1a4866503ad6130658e227d0fbcbfab722` covering 53 files.

## 1. Frontier 1: settled in general, not only for Delta = 1, 2, 3

**Theorem (unrestricted lift bound; Lean `unrestricted_lift_bound`, `no_lift_of_mu_gt`).** Let D = sum_{r<=R} u_r (x) v_r (x) w_r with D = T (mod 2) and parity defect b = (D-T)/2. Suppose
L = sum_r (u_r+2du_r)(x)(v_r+2dv_r)(x)(w_r+2dw_r) + sum_{s<=Delta} x_s = T (mod 4),
where the x_s are ARBITRARY integer rank-one tensors. Then sum_s x_s = 2E over Z, E = b + J_D(d) (mod 2), and rank_F2 flatten_i(E) <= Delta for i = 1, 2, 3. Hence Delta >= max_i mu_i(D).

**Key lemma (Lean `even_sum_halves_rank_le`).** If sum_{s<=n} A_s W_s^T = 2N over Z (with A_s, W_s integer vectors), then N mod 2 is a sum of at most n rank-one matrices over F2. The proof inducts on n:
- If A_n is even, write it as 2A' and peel off the term A' W_n^T.
- Otherwise pick a row i0 where A_n(i0) is odd. Shear the other left factors by A_s <- A_s - A_s(i0) A_n. Row i0 then forces W_n + sum_s A_s(i0) W_s = 2W', and A_n W'^T is peeled off.

The same bound has a one-line informal proof: rank_F2(N mod 2) <= rank_Q(N) <= n, since minors reduce mod 2. The Lean proof avoids rationals.

**What this means for the requested cases.**
- **Delta = 1** (`no_unrestricted_lift_R_plus_1`). The forced structure x_1 = 2e_1 also follows from `rank1_even_factor`: if a (x) b (x) c = 0 (mod 2), then a, b or c is even.
- **Delta = 2** (`no_unrestricted_lift_R_plus_2`, `delta2_cases`, `delta2_paired_odd_form`). There are two cases:
  - Both terms have an even factor.
  - The factors agree mod 2 (`rank1_unique_f2`; the sign of x_2 is absorbed because -1 = 1 in F2). Then x_1 + x_2 = 2(abc + (da)bc + a(db)c + ab(dc)) (mod 4).

  Every flattening has rank at most 2, so max_i mu_i >= 3 rules out 47 -> 49 (and 60 -> 62).
- **Delta = 3.** The sharp bound is 3 in every mode. The hand case analysis agrees with the general theorem: when all three terms are odd, two factor directions coincide modulo 2 and the third factors sum to 0. The naive bound of 4 in the shared modes collapses to 3 because a_3 = a_1 + a_2. Sharpness for general Delta: Delta even-factor terms with independent factors reach rank Delta exactly (`delta_bound_sharp` for Delta = 2).
- **New structural fact (exhaustive, `small_cases.py`).** Unrestricted pairs do NOT preserve the tensor-rank bound that even-factor pairs give. (1,0)^3 + (3,2)(x)(1,2)(x)(1,2) = 2W (mod 4), and the W tensor has F2 rank 3. In 2x2x2 the halves reachable with Delta = 2 are exactly rank<=2 (190) together with tangent tensors (136), for a total of 244 of 256. The 12 tensors missed have rank 3 and are not tangent. So the exact Delta = 2 criterion is: the coset b + im J_D meets sigma_2 ∪ Tan, not just "rank <= 2".

**Lean receipt.**
- Package `lean/Mod4Lifting` (Core, Rank1, Matrix, Lift, Axioms), Lean 4.37.1, Init only. `lake build --wfail` succeeds (15 jobs).
- 0 `sorry`, 0 `axiom` declarations, 0 `native_decide`; the grep for these is empty.
- `leanchecker --fresh` exits 0 for Core, Rank1, Matrix, Lift, Axioms and the root module, at 37-41 s each.
- `#print axioms` for all 14 headline theorems gives `[propext, Classical.choice, Quot.sound]`.
- Bridge not formalized: the computed mu values enter as the hypothesis `hmu`, and the Lean tensors are indexed by Nat.

## 2. Frontier 2: the 21-cell table

**2A.** The f444 mode-1 subspace span(p1=16, p2=2184) was rebuilt: syndrome span rank 375, feasible. `verify_witness.py` shares no code with the C++. It solves J_D d = E + b, with |d| = 211 entries, and checks that sum_r (u+2du)(v+2dv)(w+2dw) + 2E = T (mod 4) at all 4096 entries. E has weight 23, flattening ranks (2,5,5) and mode-1 slices {3,4,7,11}. So mu_1(f444) = 2 exactly.

**2B.** The new structured scan takes p1 = e_i (16 choices) and p2 over all nonzero vectors (Gray code). It quotients exactly by V(p1), then applies a 320-bit random projection filter (512-bit for 4x4x5 mode 1). Every hit is retested exactly, so filter hits equalled exact hits in every run (no false positives). Each cell was capped at 30 s in pass 1 and 55 s in pass 2. Every new mu = 2 cell has an independently replayed integer mod-4 witness (`results/witness_replays.txt`).

| scheme | mu_1 | mu_2 | mu_3 | witness E flattening ranks | R+1 lift | R+2 lift |
|---|---|---|---|---|---|---|
| f444 | **2** | **2** | [2,3]* | m1 (2,5,5); m2 (9,2,8) | excluded | open |
| path47 | **2** | [2,3]* | **2** | m1 (2,10,11); m3 (5,5,2) | excluded | open |
| optf444 | **2** | **2** | **2** | (2,7,8); (7,2,7); (6,6,2) | excluded | open, flattenings cannot exclude it |
| atgl | **2** | **2** | [2,3]* | (2,6,6); (7,2,7) | excluded | open |
| c3 | [2,3]* | **2** | **2** | m2 (6,2,7); m3 (5,6,2) | excluded | open |
| f445 | [2,4] | [2,4] | [2,3] | none | excluded | open |
| optf445 | **2** | [2,3] | [2,3] | m1 (2,7,8) | excluded | open |

- 12 of the 21 cells are exact (mu = 2); 9 stay open.
- `*` marks the four 4x4 cells where the weight-1 family is exhausted: all 16 x 65535 subspaces span(e_i, q) were tested and none is feasible. mu may still be 2 through a subspace without a coordinate vector.
- 4x4x5 modes 2 and 3 (dimension 20) covered less than one p1 within the cap. The f445 mode-1 scan covered 4 of 16 p1.
- **No mu_i >= 3 was proved.** So no R+2 lift is excluded, and no R+2 lift was found either.
- R+2 probe:
  - An exact "box" test checks whether the coset meets P1 (x) P2 (x) F2^c with mode-3 rank <= 2, and then classifies the result against sigma_2 ∪ Tan.
  - For optf444, f444, path47 and atgl, the first feasible mode-1 P1 was combined with all P2 = span(q1, q2) with weight(q1) <= 2 and arbitrary q2: 136 x 65535 subspaces each. Every box was infeasible (0 filter hits).
  - The directly tested pairs of found mode-1 and mode-2 subspaces were also infeasible (kernel dimension 4).
  - This is evidence against a 47 -> 49 local lift near these schemes, not a proof.

**2C.** f444 dual certificates: 3 x 65535 tensors lambda, generated by `lift` in single-thread deterministic mode.
- `verify_cert.cpp` is new code that shares nothing with the generator. It rebuilds T, D, b and the J_D^T rows from the .fac file and checks J_D^T lambda = 0, <lambda,b> = 1 and p^T flatten_i(lambda) = 0, plus full coverage with no duplicates.
- Result: mode 1, 2 and 3 each have 65535 lines, 0 bad, 0 duplicates, 0 missing, about 2.9 s per mode. A certificate with one flipped bit is rejected (exit 1).
- The stream SHA-256 values are in `results/f444_dual_cert_sha256.txt`. They were reproduced byte-for-byte by a clean `reproduce.sh` run (74 s with Lean skipped).

## 3. Hygiene

- **C++.** `-std=c++17 -O3 -Wall -Wextra -Werror` is clean for `lift.cpp` (both PW widths) and `verify_cert.cpp`. In `verify_cert.cpp` all index and size arithmetic is in `std::size_t`. In `lift.cpp`, tensor dimension products, idx() and nvars are computed in `std::size_t`. Small bounded bit-position products (`w * 64`, 2x2x2 codes) remain in int. CodeQL itself was not run.
- **Python.** 0 `assert`s. `small_cases.py` and `verify_witness.py` pass under `-I -B`, `-I -O -B` and `-I -B -W error`.
- **README gate.** `verify_apros_gate.py deliverable/README.md --dupes --strict` gives 0 failures, 0 warnings.
- **Leak check.** A grep of `deliverable/` for home paths, internal IDs and model/vendor names is empty. One exception: `data/seeds/NOTICE` keeps the CC-BY attribution for the original factor source, including its GitHub URL, because the licence requires it. One internal file reference was removed from that copy.
- **Processes.** No orphans: every search ran under `timeout 120`.

## 4. Why-peel (T1-T4, false-bedrock check)

- **T1. What blocks 47 -> 48?** The coset b + im J_D contains no tensor whose flattening has rank 1, in any mode, for any of the 7 schemes. This is now an obstruction for unrestricted extra terms, not only even ones.
- **T2. Why did V24 need even factors?** It bounded tensor rank. The right invariant is flattening rank, which is subadditive and survives halving (key lemma). Tensor rank does not survive halving (the W example), so the even-factor restriction was a false bedrock for the flattening bound. For tensor rank it is a genuine restriction.
- **T3. What blocks 47 -> 49?** Only mu_i >= 3 in some mode, or the sharper sigma_2 ∪ Tan criterion. optf444 has mu = (2,2,2), so for that scheme only the sharper criterion can work.
- **T4. Deeper.** Deciding R+2 needs a search over multilinear-rank-(2,2,2) points of an affine space of dimension about 2117. The box test is the right primitive. An exhaustive version needs all feasible mode-1 subspaces, which is out of reach of the current scan (about 7 x 10^8 subspaces).

## 5. Law-4 tags

- N0: rank-one divisibility and uniqueness over F2, and the minor argument rank_F2 <= rank_Q (standard facts).
- N1: 10 new exact mu = 2 cells (f444 m1 and m2, path47 m1 and m3, optf444 m1-m3, atgl m1 and m2, c3 m3) plus 2 reconfirmed (c3 m2, optf445 m1), each with an independent replay; the weight-1 exhaustion in 4 cells; the f444 dual-certificate replay; the 2x2x2 reachable-set census (244/256).
- N2 (provisional, no prior-art search done): the unrestricted lift bound Delta >= max_i mu_i for arbitrary extra terms, with its Init-only Lean proof; and the observation that unrestricted Delta = 2 corrections reach exactly sigma_2 ∪ Tan, which strictly contains rank <= 2.

## 6. Files

- `src/`: `lift.cpp` (exhaustive, cert, wit, scan, box and boxscan modes), `verify_cert.cpp`, `verify_witness.py`, `small_cases.py`, `run_scan*.sh`, `run_witnesses.sh`, `reproduce.sh`.
- `logs/`: `scan_all.log`, `scan_pass2.log`, `boxscan.log`, `f444_certgen.log`.
- `results/`: witnesses and replays.
- `work/`: three certificate streams of 67 MB each. They are reproducible and not in the deliverable.
- `lean/`: package, `build.log`, `leanchecker_fresh.log`, `print_axioms.log`, `root_checker.log`.

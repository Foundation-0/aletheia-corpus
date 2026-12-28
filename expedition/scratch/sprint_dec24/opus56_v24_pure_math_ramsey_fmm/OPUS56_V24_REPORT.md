# V24 report: Ramsey witness audit and mod-4 lifting obstructions (resumed and finished 2026-12-27)

## 0. Resume hygiene
- Orphans from the timed-out run were killed and reaped: the `mu2` exhaustive dim-2 "pairs" search (11 min, unbounded), the `verify_mu.py certs` stream (8 min, 200 MB in /tmp), and the Python `cayley_verify` D21 job (`timeout 7000`). No V24 processes are left.
- The Lean root module `lean/V24.lean` was missing, so `lake build` failed. I added it, and the build now passes.
- I replaced the 19 bare `assert`s in 5 `.py` files with explicit `raise SystemExit` checks (rewritten via AST, and every file still parses). In `mu.cpp`/`mu2.cpp` the `idx()`, tensor-index and `nvars` products now multiply in `std::size_t`. After recompiling, c3 mode 2 gives the same `[173,209] => mu_2 >= 2` as before.

## 1. Track A: audit of the claimed witnesses (`trackA/hverify.log`)
| claim | vertices | group order | subsets checked | monochromatic | verdict |
|---|---|---|---|---|---|
| R(4,4,4;3) >= 102 | 101 = 2x49 + 3 apexes | 147 | 4082925 (all C(101,4)) | 0 | VALID |
| R(6,6;5) >= 87 | 86 = 83 + 3 apexes | 6806 | 470155077 (all C(86,6)) | 0 | VALID |
- The orbit counts match what was supplied (1162 and 5159 t-orbits). Colour classes: 56645/49539/60466 and 17409748/17416554.
- Extra symmetries (`hsym.log`): the 101-point witness is invariant under all 3 apex transpositions but not under the copy swap. The 86-point witness has no apex-transposition symmetry.
- Cayley exclusions (`cayley_frontier.log`, exhaustive over all connection sets, which are unions of inverse classes):
  - Abelian: Z17 (3,6), Z35 (4,6), Z39 (3,10), Z43 (5,5) and Z42 (5,5) have 0 feasible sets. Z13 (3,5) has 3 and Z41 (5,5) has 20, matching the known Paley-type graphs.
  - Non-abelian, all 0 feasible: F39 (3,10); D21, AGL(1,7), Z2xF21, Z3xD7 and Z7xS3 at order 42 for (5,5). D21 has 2^31 sets and took 6997379 nodes in 4 s.
- Independent Python recheck (`cayley_verify.log`): every pruned branch carries an explicit clique, and the leaf counts are complete (e.g. 16777216/16777216 for AGL(1,7) and Z3xD7). This covers 11 of the 12 groups. **D21 is checked by the C++ search only**: its Python recheck is too slow for the 120 s cap and was stopped.
- R(3,6), n=17 (`r36_n17_result.json`): an explicit (3,6)-graph with 42 edges and degrees 5^16 4^1, brute-force checked (0 triangles in C(17,3), 0 independent 6-sets in C(17,6)). Every one of the 256 circulants on Z17 fails (219 have a triangle, 37 an independent 6-set).
- Lean Parity-Deficit theorems (`ParityDeficit.lean`, `R36Witness.lean`): handshake for r-uniform hypergraphs, `parity_deficit_not_regular`, `deficient_count_bounds`, `regular_odd_order_even_degree`, `r36_n17_extremal_not_regular`, `r36_n17_regular_le_34` and `r3k_regular_gap`. The witness properties are checked by `decide` (triangle-free, no independent 6-set, 42 edges, degrees), along with `no_circulant_36`.

## 2. Track B: General Rank-Deficit Lifting Lower Bound
**Theorem.** Let T be in Z^{a x b x c} and let D = sum_{r<=R} u_r (x) v_r (x) w_r be congruent to T mod 2. Let b(D) = (D - T)/2 mod 2, and let J_D be the F2-linear map (du,dv,dw) -> sum_r (du_r (x) v_r (x) w_r + u_r (x) dv_r (x) w_r + u_r (x) v_r (x) dw_r). Suppose the lift L = sum_r (u_r+2du_r)(x)(v_r+2dv_r)(x)(w_r+2dw_r) + sum_{s<=Delta'} x_s is congruent to T mod 4, where each x_s has a factor congruent to 0 mod 2, so x_s = 2 e_s with e_s a rank-1 tensor mod 2. Then Delta' >= max_i mu_i(D), where mu_i(D) = min_X rk_F2 flatten_i(b + J_D X).
**Proof.** Expanding modulo 4 (`lift_expand`, `triple_expand`) gives L = D + 2 J_D(d) + 2 sum e_s mod 4. Hence 2(b + J_D d + sum e_s) = 0 mod 4 (`coset_reduction`). So sum_s e_s lies in the coset b + im J_D, and rk flatten_i(sum e_s) <= Delta' (`lifting_lower_bound_mode1/2/3`, where modes 2 and 3 are obtained by axis swaps). With Delta' = 0 this says that b not in im J_D rules out a rank-R lift (`no_lift_rank_R`).
**Dual certificate criterion** (`dual_certificate_excludes`). Let lambda be in ker J_D^T with <lambda,b> = 1. Then <lambda, b + J_D X> = 1 for every X, so for any F in the coset, <lambda, F> = 1. If every element of a set S of tensors pairs to 0 with lambda, the coset misses S. In particular, if p^T flatten_i(lambda) = 0 (lambda annihilates p (x) Q for all Q), then no F with flatten_i(F) = p (x) Q lies in the coset. So mu_i >= 2 holds iff for each nonzero p in F2^{d_i} some lambda in ker J_D^T has <lambda,b> = 1 and p^T flatten_i(lambda) = 0. Equivalently, b is not in im J_D + {p (x) Q}. This takes one linear-algebra test per p, with no search over X. `LiftingToy.lean` is a machine-checked instance of the theorem, with 3 certificates covering every p.

## 3. Track B: exact mu table over F2 (`logs/mu_exhaustive.log`, `logs/ub.log`, `logs/echeck_all.log`)
The lower bound 2 comes from all 2^{d_i}-1 vectors p in each mode tested exhaustively, with 0 feasible. The upper bound comes from an explicit E in b + im J_D that passed the independent `verify_mu.py echeck`, which rebuilds the integer decomposition and confirms it equals T mod 4.
| tensor | R | rank J / left-kernel dim | mu_1 | mu_2 | mu_3 | rank-R lift | rank-(R+1) lift |
|---|---|---|---|---|---|---|---|
| f444 (4x4x4) | 47 | 2117 / 1979 | [2,3] | [2,3] | [2,3] | excluded | excluded |
| path47 | 47 | 2117 / 1979 | [2,3] | [2,3] | [2,3] | excluded | excluded |
| optf444 | 47 | 2117 / 1979 | [2,3] | [2,3] | [2,3] | excluded | excluded |
| atgl | 47 | 2117 / 1979 | [2,3] | [2,3] | [2,3] | excluded | excluded |
| c3 | 47 | 2117 / 1979 | [2,3] | **2** | [2,3] | excluded | excluded |
| f445 (4x4x5) | 60 | 3163 / 3237 | [2,4] | [2,4] | [2,3] | excluded | excluded |
| optf445 | 60 | 3158 / 3242 | **2** | [2,3] | [2,3] | excluded | excluded |
| m444 (integer, rank 49) | 49 | 2155 / 1941 | 0 | 0 | 0 | exists (b in im J) | n/a |
- None of the 7 binary decompositions lifts modulo 4 with R or R+1 terms. A lift with R+2 terms is excluded where mu_i = 3, but that is not decided here: every mu_i >= 3 question is still open, so no table entry shows 3 or more.
- c3 (mode 2) and optf445 (mode 1) have mu = 2 exactly. In both, a mod-4 integer decomposition with R + 2 slices, built from 12 and 9 even-factor rank-1 pieces, was confirmed by full expansion.
- The interrupted `mu2` pairs run printed `FEASIBLE dim-2 subspace p1=16 p2=2184` for f444 mode 1. It did not write the witness E, so this was not independently rechecked, and the table keeps [2,3].
- The f444 dual-certificate file (3 x 65535 lambdas) was generated, but its independent stream check was stopped by the time limit. The lower bounds rest on the C++ exhaustive primal elimination, which reports the syndrome span rank for each p.

## 4. Lean 4.37.1 replay (`lean/leanchecker_fresh.log`)
- `lake build --wfail`: success (13 jobs). 0 `sorry`, 0 `native_decide`, 0 `axiom` declarations, 0 Mathlib (Init only).
- `leanchecker --fresh -v` on V24.ParityDeficit, V24.R36Witness, V24.LiftingCore, V24.LiftingToy and the V24 root: each about 40-47 s, root exit 0.
- `#print axioms` for 15 headline theorems: only [propext, Classical.choice, Quot.sound]. No sorryAx, no Lean.ofReduceBool.

## 5. Why-Peel (T1-T4)
- T1 (what blocks): the parity defect b(D) is not in im J_D for every binary 4x4 rank-47 and 4x4x5 rank-60 decomposition tested, and is not in im J_D + rank-1 either.
- T2 (why): the left kernel of J_D is large (about 1979 dimensions), and in each mode some lambda with <lambda,b> = 1 kills every p (x) Q. The defect is spread across all slices, not concentrated in one.
- T3 (deeper): mu_i lies between 2 and 3 because the coset b + im J_D holds low-weight tensors (weight 34 to 45) whose slice supports cover 2 or 3 coordinates in the best mode. Coordinate-slice witnesses reach 2 only for c3 and optf445, which hints that orbit structure decides this.
- T4 (Ramsey analogue): in Track A the obstruction is parity of degrees. For odd n, a regular colouring forces an even degree, so the deficit is at least 1. In Track B it is parity of the lift. Both are mod-2 linear certificates that rule out a configuration without search.

## 6. Novelty tags (Law-4)
- N0 (re-verification of known material): the R(4,4,4;3) >= 102 and R(6,6;5) >= 87 witness audits, the abelian Cayley exclusions, and the R(3,6) n=17 graph.
- N1 (new exact computation): the non-abelian order-42 and F39 Cayley exclusions with explicit-clique recheck; the full mu_i table with 21 independently checked mod-4 witnesses; mu = 2 exactly for c3 and optf445.
- N2 (new theorem plus formalisation): the General Rank-Deficit Lifting Lower Bound with its dual-certificate criterion, machine-checked in Init-only Lean with 0 custom axioms. Prior-art search was not done in this run, so N2 is provisional.

## 7. Integrity receipt
- `SHA256SUMS` covers 54 files (README, trackA, trackB, lean). `sha256sum -c SHA256SUMS`: all OK. Manifest SHA-256: `90d42dc2999bc4122e8a8ea76cd0238c418b22d968deb20875c42d8dc4b63386`.

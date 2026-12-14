All files read in full. Here is the audit.

## 1. README.md — claims and scope honesty
- The 25 Lean theorems are exactly the 25 `#print axioms` entries in `VerifyAxioms.lean` (MassGapTunnelingCerts.lean: theorems 1–25 all present, no extras). The "certified brackets" are presented as outputs of the verifiers, not as independently proven in-repo, and the scope note (README.md:80-82) explicitly disclaims the infinite-dimensional continuum bridge, attributing it to Simon 1983 / Kato 1949 / Bazley & Fox 1961. No overclaiming found.

## 2. python/ym_massgap_exact.py — zero-float exactness
- Imports only `argparse/json/math(gcd,isqrt,lcm)/fractions/pathlib`; all arithmetic on `Fraction`/int. `rat_to_dec10`/`rat_to_sci12` are pure-integer floor/ceil. No float ops.
- Weyl dual residual `D + D†` checked exactly (line ~470: `if resid: raise`), parity annihilators `cas_x`/`cas_y` applied, sector metadata/Hamiltonian pinned against canonical operators, `Yt` exact PD via graded Bareiss with divisibility-invariant guard, `Q Y_t Q^T` lift, D4 swap reduction.
- Machin pi bracket re-derived and enforced against cert `pi_lo/pi_hi`; Gershgorin enclosure checked row-by-row before PD of `G_up`; Newton–Schulz `Y = 2K − K G K` built exactly; deflation guards (`len(deflators) > r_def` raise, `c ≤ 0` raise); Kato interior dichotomy guard `e1_a1_eta >= a1_e2_bf_lb` raises; 2×2 Courant–Fischer via PD of `S2` and `mu·S2 − T2`; unconditional D4 ordering chain verified; DW barriers pinned to {1, 3/2, 2, 5/2, 3} with parity-pinned Hermite vectors and strict `gap_lb > 0`. All sound.

## 3. c/ym_massgap_cert.c — zero-float C11, memory safety, parity
- No `float`/`double`/`math.h`; custom base-2³² BigInt (Knuth Alg. D division with qhat correction), BigRat with normalize/gcd cross-cancellation. All allocations through checked `xmalloc/xcalloc/xrealloc`; full cleanup paths for LeakSanitizer. Graded diagonal congruence mirrors the Python scaling (min-sq-root denom clearing + power-of-2 shift) and both share `bareiss_int_pd` with exact-divisibility `bi_divexact`. Logic mirrors the Python verifier 1:1; parity enforced externally by `cmp -s` byte-for-byte in check.sh step 4. No memory-safety flaws found.

## 4. Lean files — 25 theorems, non-vacuous, genuine
- All 25 theorems have real hypotheses and non-trivial conclusions; no `sorry`/`axiom`/`omega`/`native_decide`/Mathlib (only `decide`, which is permitted). Theorem 24's `hD_sym ∧ hD_zero` are consistent (force `omega_D = 0`, proven) — not vacuous. Kato dichotomy (Thm 5) genuinely covers both `Ek ≤ beta` and `Ek > beta` without orthogonality assumptions. `VerifyAxioms.lean` audits exactly those 25 names.

## 5. Tests, check.sh, SHA256SUMS, CI
- `test_massgap_mutations.py`: 22 mutations spanning Weyl residual/commutators/annihilators/Yt PD/symmetry/Q/D4/H-pinning, BF pi/Gershgorin/PD/Newton–Schulz/deflator rank+sign/strip ordering, 2D Hermite CF bound + parity, DW barrier + parity up to a=3; zero bare `assert`s (all failures `raise RuntimeError`); baseline pass required before mutation loop.
- `check.sh`: 7 gates — hygiene AST walk (no bare asserts, no float tokens, only gcd/isqrt/lcm), `sha256sum -c`, dual C11 builds incl. ASan/UBSan `-Werror`, 5-way byte parity, graded benchmark thresholds, mutation + Wilkinson replay, Lean build + `leanchecker --fresh` + banned-token scan + ≥25-theorem axiom check.
- Workflow: all three actions pinned to full SHAs (`checkout@11d5960…`, `setup-python@a26af69…`, `cache@0057852b…`); Lean 4.36.0 tarball and binary verified by SHA-256 before use.

No soundness bugs, vacuous theorems, missing guards, memory-safety flaws, or overclaims detected.

VERDICT: PASS
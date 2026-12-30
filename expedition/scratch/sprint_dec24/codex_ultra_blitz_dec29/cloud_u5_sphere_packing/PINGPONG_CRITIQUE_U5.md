# PINGPONG CRITIQUE — Cloud U5 spherical-code batch (21 entries)

Local adversarial audit performed 2026-12-29 UTC in
`cloud_u5_sphere_packing/`. All findings below were produced by independent
local execution, not by trusting the source report.

## 1. Independent verification results (reproduced locally)

| Check | Result |
|---|---|
| Extracted verifier source SHA-256 | `b33557c6aaaf654b1f6edac419e55d9c1bdedc83f75a4b23def34d9b179e268b` — matches report |
| `python3 -I -B` | RC=0, stdout 766 bytes, stderr empty |
| `python3 -I -O -B` | RC=0, stdout 766 bytes, stderr empty |
| `python3 -I -B -W error` | RC=0, stdout 766 bytes, stderr empty |
| Stdout SHA-256 (all 3 modes) | `9cde147e49a4fb600687770b083d668369befd4ebf8dfd8ef21c48b8e7a4dea5` — byte-identical, matches report |
| Canonical data hash | `2287a5b1b6a64fca4c3c33e0b7e88b0a8a95d8b133f9f19c84a290fe349ddb5b` — matches report |
| Pair count | 85,491 per version — matches report |
| Mutation rejection | 10/10 rejected (verifier self-tests; PASS line only prints if all rejected) |
| Bare `assert` statements | 0 (uses explicit `need()` raising `ValueError`) |
| External dependencies | 0 (Python stdlib only) |

### Independent arithmetic cross-check (not reusing verifier code)

I recomputed all 13 exact rational scores from the Section 2.1 displacement
parameters using the Theorem 1 closed form `c_d(a) = (s_d + e_d(a))/(1 + e_d(a))`
with `s_22 = 1/12`, `s_23 = 1/11`, `e_22(a) = 86a^2 - 4a/3`,
`e_23(a) = 54a^2 - 6a/11`, in exact `Fraction` arithmetic:

- 13/13 recomputed fractions are **identical** to the Section 1.3 claimed fractions.
- 21/21 upward-rounded 12-decimal ceilings reproduce the Section 1.2 table values.
- 21/21 new ceilings are **strictly smaller** than the embedded published baselines.

During this cross-check I initially flagged d=22, N=77 as a mismatch
(83333333263 vs 83333332263). Root cause: a transcription typo in my own test
harness, not in the report. The report value 0.083333332263, the verifier
stdout, and the improvement column (1,067 units) are all mutually consistent.
**No discrepancy in the report was found.**

### Exporter smoke test

`python3 -B export_codebook.py 23 88` exits RC=0 and emits a 143,001-byte JSON
codebook with exact integer numerators over a common denominator, exact
`maximum_cosine`, `minimum_squared_distance`, and `decoding_radius_squared` as
reduced fractions. Schema field `index_bits` = 7 for N=88, consistent with the
report's seven-bit claim.

## 2. Law 4 audit of all 21 entries

### 2.1 Self-contained witness check

**All 21 entries possess a self-contained, offline-replayable witness.** The
verifier deterministically reconstructs every coordinate from the binary
polynomial `g(X) = X^11+X^9+X^7+X^6+X^5+X+1` over F_2, the 77-block Witt
design, explicit pair lists, and exact rational parameter schedules. No
downloads, no network, no search code. Every entry is checked with exact
integer/rational arithmetic: unit-norm realization identity
`(r^2-b)^2 + 4r^2b = (r^2+b)^2`, per-pair inequality
`B^2 v_ij^2 <= A^2 n_i n_j`, and exact tight-pair counts (1,005 for d=22,
1,650 for d=23).

**No entry lacks a verifiable witness.**

### 2.2 Entries already matched or known-suboptimal in published tables (flagged)

| Entry | Flag |
|---|---|
| 22/79 | Published entry is an orthogonal extension (Ericson–Zinoviev) already **marked suboptimal** in the live table. Strict improvability was known; this batch quantifies it. |
| 23/102 | Same flag: published entry is an orthogonal extension already marked suboptimal. |
| 23/96 through 23/101 | Baselines are **inherited** by deletion from the published 102-point configuration, not direct constructions. Improvements at these cardinalities are partly artifacts of inheritance and will move if the 102-entry changes. |
| 22/78 | Baseline attributed to Crawford 2026; the inspected Crawford repository documents related finite-geometry construction, deletion, and exact integer verification methods — **relevant prior art** for the mechanism, though not for these exact parameters. |

### 2.3 Fragility flags

- **Snapshot-relative baselines.** The verifier embeds the table values as
  inspected on 2026-12-29. The live table changes over time; these are
  improvements relative to a snapshot, not permanent records. Several margins
  are tiny (9 units of 10^-12 at 23/101 and 23/102; 308 units at 23/99–100) and
  would be erased by any future table update at those entries.
- **Deletion-inherited entries.** 22/78 and the odd d=23 cardinalities are
  produced by deleting points from a parent construction (`out[:n]`). Their
  certificates are genuine (each n is separately checked), but they inherit
  the parent's geometry and offer no independent construction.
- **No Lean formalization.** The report explicitly states no Lean code was
  produced or compiled. The entire certificate rests on the Python exact
  verifier. A Lean 4.37.1 formalization is an open gap (see recommendations).
- **No external submission.** Nothing was submitted to the live table; no
  acceptance by the table maintainer is claimed. Formal N1 novelty status
  remains pending the full-text prior-art audit.
- **Tight-count brittleness.** The exact tight-pair equality counts make the
  certificate self-checking but brittle: any parameter change invalidates the
  count and the verifier correctly rejects it (confirmed by the loosened-cosine
  mutation test).

## 3. Verdict on the 21 entries

All 21 entries survive independent local replay with byte-identical hashes,
exact rational arithmetic, full mutation rejection, and an independent
closed-form recomputation of every claimed score. The mathematics is sound as
a finite construction certificate. The weaknesses are procedural (snapshot
baselines, known-suboptimal parents, no Lean formalization, no external
submission), not arithmetic.

## 4. Recommended next targets for Opus 5.6

Ordered by expected value per unit of search effort:

1. **d=22, N=80..102 (A-family extension).** The `recipe()` machinery already
   parameterizes the 77-block Witt base plus poles up to N=79. Extending the
   pole count and pair schedules to N=80+ is the nearest untouched territory;
   the live table's d=22 entries above 79 are the direct comparison set.
2. **d=23, N=103..112 (B-family extension).** The 100-point Higman–Sims base
   plus poles currently stops at 102. Additional poles/pairs or a second
   Higman–Sims-style layer are the natural continuation.
3. **d=21, N=77..100.** The Witt design vectors `u_B` live in the zero-sum
   subspace of R^22, i.e. an effective 21-dimensional space, and the published
   21/77 entry is the same base configuration this batch perturbs in d=22.
   Applying the pair-perturbation machinery directly in d=21 targets a table
   region this batch did not touch.
4. **d=24 via Leech-lattice minimal vectors.** The 196,560 minimal vectors of
   the Leech lattice give a rich, highly symmetric base configuration in
   d=24; subset selection plus the same perturbation/deletion machinery could
   improve many d=24 table entries at once. Highest upside, highest effort.
5. **d=17..21 kissing-adjacent entries** following Cohn–Li 2024
   configurations, applying deletion + perturbation to those published bases.
6. **Lean 4.37.1 formalization of the verifier** ( Witt design reconstruction,
   the norm identity, and the pair-inequality check for at least the flagship
   23/88 entry) to close the certification gap flagged in 2.3.

Priority recommendation: target (1) d=22 N=80..90 first — smallest incremental
effort, directly extends verified machinery, and the d=22 table above N=79 was
not improved by this batch.

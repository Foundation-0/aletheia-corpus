# Repair receipt CLAUDE-OPUS-65B

Repairs of the findings in `AUDIT_OPUS65_VERDICT.md`. No theorem or numerical bound was changed or withdrawn; all
tables come out the same with the repaired verifier. Short names: V = `verify_equiangular.py`,
M = `mutate_equiangular.py`, R4 = `run_r4.py`, MS = `MANUSCRIPT.md`, REP = `OPUS65_EQUIANGULAR_2DIST_REPORT.md`.

## Blockers

| item | repair | where |
|---|---|---|
| B1 | Every check records one key per treated case, containing the computed data; repeated keys, a wrong number or a wrong digest fail `manifest_guard`. Repeated registration of a check fails too. The proofs over spectra (d = 19, 23, 29, 31, 32, 36, 38) and the table engine also require that the spectra used are pairwise different and equal to a set built by a second enumeration (Hermite matrices). | V:59 `Ledger`, V:290 `hermite_factors`, V:348 `certified_spectra`, V:369 `exact_cover`, V:636, V:1419 manifest, V:1461, V:1472 |
| B1 mutants | Duplicate, replace-one, pad, omit, early return, double registration, and all surviving mutations listed in the audit. All are killed by `manifest_guard`, except the disabled kappa_1 branch, which is killed by `kappa_one_dimension_30`. The audit's own reproduction script now gives FAIL, exit 1. | M:148-169 |
| B2 | False lattice statement removed. The report now says "algebraic integers", gives the example 2K_4 + 4K_1 with 2 +- sqrt(33), and names q(0)q(1) as the source of the obstruction. Diagonals are stated as 1, 2, 3 or 5. The example is also in the manuscript and is verified. | REP:46, REP:48, MS:85, V:717 |
| B3 | Simplex argument deleted. New finite example, ratio exactly 7: the 11011 lines of PG(5,3) give 11011 unit vectors in R^364 with s = 1/4, t = 0, while N_{1/7}(365) <= 10194 by the new Lemma 7.3 (N_{1/7}(d) <= 28d - 26, short proof included). Remark 7.2 gives the audit's argument that the eight numerical bounds hold for either sign. Corollary 7.1 is unchanged. | MS:299-313, V:1248, V:1276, V:1287, V:1305, M:137-141 |
| B4.1 | Theorem 5.2 presented as a generalization and reformulation of Greaves 2018, Lemma 4.5 and Cor. 4.6; GSY 2021, Lemmas 2.7-2.8 and Section 3 cited for the spectral reduction. d = 29 and the six C rows are `N0`-derivable. | MS:53, MS:55, MS:221, REP:22, REP:26, REP:38 |
| B4.2 | Theorem 4.3 is `N0`-derivable from Greaves 2018, Cor. 2.8, with a self-contained alternative proof; the five D rows likewise. | MS:57, MS:171, REP:23, REP:39 |
| B4.3 | (11, 84) is `N0`: excluded by GKMS 2016, Thm. 5.25 (23 <= 16 is false). | MS:59, REP:42 |
| B4.4 | Tensor construction credited to GKMS 2016, Prop. 5.11 and Lemma 5.12, upper bound to DLY 2026, Lemma 2.4; rebuilt in the verifier. First publication at 1/7 is stated as uncertain. | MS:61, MS:289, REP:29, V:1044 |
| B4, remaining claims | `N2_provisional` is kept only for Theorem 1.1 (first member `N0`-derivable), d = 31, 36, 38, the U rows, and the Z rows (9, 49), (11, 71). The arithmetic behind the reclassified C, D and (11, 84) rows is checked. | MS:63, MS:269, REP:24-25, REP:40-41, V:1178 |

## Warnings

| item | repair | where |
|---|---|---|
| W1 | N(18) <= 59 attributed to Greaves-Syatriadi 2024; GSY 2023 had 57-60. | MS:49, MS:344, REP:12 |
| W2 | Known exact dimensions 21, 25, 28, 35, 43 listed; references for the classical systems added. | MS:250, MS:291, REP:14 |
| W3 | `argparse` without abbreviations in all three programs; unknown arguments give exit 2. The receipt is written only with `--write`. R4 tests nine bad arguments on every run. | V:1483, M:196, R4:24, R4:44, R4:92 |
| W4 | Sturm sequences evaluated at 0 and 1 themselves; the stepping search and the end point 10^6 replaced by signs of elementary symmetric functions, both kappa branches separate; Theorem 4.2 decided by squaring, with an explicit integrality test of the defect. | V:156, V:162, V:416, V:465, V:794 |
| W5 | One `hygiene` dictionary for all three programs, including powers with negative or variable exponents, `complex`, `pow`, and an import list; case keys accept exact types only. The constant comparison 45 <= 48 is replaced by the polynomial inequality for the square root, derived from the same expressions as the rest of the proof. | V:39, V:48, V:655, V:1094, M:21-29, M:120 |
| W6 | Early exit removed, so every integer of the box is tested; second enumeration covers all degrees and both leading coefficients; histograms by degree are fixed and printed. | V:193, V:290, V:738, MS:107 |
| W7 | Output labels each check by kind and lists quoted data and search cutoffs; external and constructed controls are separate checks; M_1 congruence, seven ratio-7 inputs and the 18 of 32 exclusions in dimension 30 are tested. | V:486, V:948, V:1236, V:1248, V:1374, V:1401, V:1452, MS:329-331 |
| W8 | Mutants are piped to a fresh interpreter and compiled in memory; no file is written. | M:179-196 |
| W9 | a >= 7 stated; Theorem 2.4 described as a formulation of known results with the original hypotheses; j, k != i in the count of triples; 276 no longer listed as an exception; docstring refers to Theorem 1.1. | MS:21, MS:65, MS:123-127, MS:149, V:1094 |

## Points to know

- **Changed usage.** Plain `run_r4.py` no longer writes the receipt; it reports whether the receipt is current. Use `--write` to regenerate it. This follows W3.
- **New mathematics, not audited.** Lemma 7.3 and Proposition 7.4 were written for B3. The verifier checks the constants, the matrices on two explicit systems, and the full design; the proof of the lemma itself has not been checked by anyone else.
- **Sources.** The cited statements of Greaves 2018, GKMS 2016, GSY 2021 and 2023, Greaves-Syatriadi, Glazyrin-Yu, Jiang et al., Lin-Yu and DLY were read in the arXiv versions. The entries [S] and [GoS] in the bibliography were added from memory and should be checked before submission.
- **Limits of the guard.** It detects lost, repeated or replaced cases. It cannot detect every weakening of a test inside a check. The hygiene test inspects the source as written and is not a sandbox.

## Final verification (Python 3.14.8)

| command | result |
|---|---|
| `python3 -I -B verify_equiangular.py` | exit 0, 29 checks, 0 failed, stderr empty |
| `python3 -I -B verify_equiangular.py --json` | exit 0, verdict PASS, stderr empty |
| `python3 -I -B mutate_equiangular.py`, whole file system mounted read-only (`bwrap --ro-bind / /`) | exit 0, mutants=143 killed=143 survivors=0 misattributed=0, stderr empty |
| `python3 -I -B run_r4.py`, then `--check` | PASS in the three modes, receipt current, no `__pycache__` |
| `run_r4.py --check` in the same read-only sandbox | PASS |
| `sha256sum -c SHA256SUMS.txt` | six files OK, exit 0 |

```
stdout  b869a4dc7a623b4089529734496c1538332773ff5dcdaf2b129198aeaf974cdf
json    cb0c5137409ecd5a791548bc461d76c465c3ad213b349a71406a96ba8e9358c7

064a08213c04f427804fc5cafbb38566abb6303368acac78e420d068399db84d  MANUSCRIPT.md
9f0b4eafae23f5ab118445331fdde3cb7f0919931a75214ee814ca98d085ed96  OPUS65_EQUIANGULAR_2DIST_REPORT.md
36b500d32010d7117a81b81a35d20626483f1ca6f172f215df65a7d4da1d6b22  verify_equiangular.py
2d664ce62d1c5d334de3915f41cf86b594296a269395e324bed3736d121fb126  mutate_equiangular.py
80b43090e0e65b630117af851fed2b15d34685a183731a2e23b2d157eb1567b5  run_r4.py
4d1d04058ba44c1359fd316277400508fa73851ab02cbd7a4c15effadbc8c747  R4_RECEIPT.json
```

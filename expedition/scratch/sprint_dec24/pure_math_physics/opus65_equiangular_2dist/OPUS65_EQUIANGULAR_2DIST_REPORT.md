# Report: equiangular lines at a prescribed angle, exact parity obstructions

Full statements and proofs are in `MANUSCRIPT.md`; this file records status, novelty tags and scope.
Tags: `N0` known result, or derivable by applying published results; `N1` new proof or structural result;
`N2_provisional` tightened bound for which no earlier derivation was found, pending a full literature sweep.
Whether a *number* was found in print is recorded separately from its tag.

## The brief versus the literature (checked 30 December 2026)

| target in the brief | status |
|---|---|
| angle 1/5, d = 18, 19, 20 | **Closed by recent preprints.** N(18)=57, N(19)=72, N(20)=90 (Djaljapayan-Liao-Yu, arXiv:2611.34855); N(19)=72 independently (Greaves-Phan-Zhu, arXiv:2612.07140). Before that, Greaves-Syatriadi-Yatsyna 2023 (Table 1) had 57 <= N(18) <= 60, and Greaves-Syatriadi (JCTA 201, 2024, 105812; arXiv:2206.04267) proved N(18) <= 59. Not attacked. |
| two-distance sets, d = 7..23 | **Maximum sizes closed** (Musin; Barg-Yu; Glazyrin-Yu): d(d+1)/2, except 275 for d=22 (for d=23 the value 276 is d(d+1)/2). Only a fixed-parameter corollary here. Uniqueness of extremal sets was not attempted. |
| angle 1/7, d = 21..43 | **Partly open.** The exact value is known where the relative bound is attained: d = 21 (36 lines), 25 (50), 28 (64), 35 (120), 43 (344). We know of no exact value in the other 18 dimensions, and they are the subject of this work. Lin-Yu (2018) list the plain relative bound as best known for d = 39..42. |

## Results

| result | tag |
|---|---|
| Lemma 2.3: defect delta forces at most delta (n even) or delta+ln 4 (n odd) exceptional eigenvalues; complete lists for small delta | `N1`; refines the divisibility and AM-GM method of Greaves-Syatriadi-Yatsyna 2021, Lemmas 2.7-2.8 and Section 3 |
| Theorems 4.1, 4.2 (unit diagonal), 4.4 (zero-weight vertices), 5.3 (residue three) | `N1` |
| Theorem 5.2 (cubic trace) | generalization and reformulation of the cubic parity obstruction of Greaves 2018, Lemma 4.5 and Cor. 4.6; the two inequalities agree for the type C spectra considered here (odd eigenvalues exactly −a, c, c+2, positive sign at the simple even eigenvalue), with no general equivalence claimed; not a new idea |
| Theorem 4.3 (odd diagonal) | `N0`-derivable from Greaves 2018, Cor. 2.8; the manuscript gives a self-contained alternative proof |
| Theorem 1.1: for a >= 7, a = 7 (mod 18), d = (6a^2-a+1)/9, the relative bound (2a+1)(a-1) is never attained | `N2_provisional`; its first member a = 7 (d = 32) is `N0`-derivable |
| N_{1/7}(d) <= 81, 131, 164 for d = 31, 36, 38 | `N2_provisional` |
| N_{1/7}(29) <= 68 | `N0`-derivable (Greaves 2018, Cor. 4.6, after the spectral reduction of GSY 2021, Section 3); value not found in print |
| N_{1/7}(d) <= 29, 41, 89 for d = 19, 23, 32 | `N0`-derivable (Greaves 2018, Cor. 2.8; also Lemma 5.9 and Cor. 5.13); values not found in print |
| N_{1/7}(d) <= 18, 32, 38, 45, 53, 98, 186, 212 for d = 14, 20, 22, 24, 26, 33, 39, 40 | `N0` (GKMS 2016, Thm. 5.21 / Greaves 2018, Thm. 6.2 / DLY 2026, Lemma 2.4); values not found in print |
| N_{1/7}(14) = 18 | derivable from existing tools: upper bound by DLY 2026, Lemma 2.4; 18 lines by the tensor construction of GKMS 2016, Prop. 5.11 and Lemma 5.12. Whether the value was published before at 1/7 is uncertain |
| Corollary 7.1 for two-distance sets with s+t < 0 and ratio 7 | the classical lift of Delsarte-Goethals-Seidel applied to the bounds above |
| Lemma 7.3 (N_{1/7}(d) <= 28d - 26) and Proposition 7.4 (the sign condition is needed) | auxiliary; no novelty claimed, linear bounds are known (Glazyrin-Yu 2018; Jiang et al. 2021) |
| 30 lines in R^14, 42 in R^16, 51 in R^17, 61 in R^18 excluded at 1/5; relative bound tight for d = 15, 21, 22, 23 | `N0` |

Additional angles (values not found in print for any of these rows):

| type | rows (d, bound) at 1/9 | rows (d, bound) at 1/11 | tag |
|---|---|---|---|
| C, cubic trace | (37, 66), (53, 150), (58, 200) | (51, 86), (89, 332), (94, 416) | `N0`-derivable: Greaves 2018, Cor. 4.6 |
| D, odd diagonal | (43, 89), (47, 109) | (52, 89), (58, 109), (73, 181) | `N0`-derivable: Greaves 2018, Cor. 2.8 |
| U, unit diagonal | (48, 115), (60, 227) | (47, 75), (82, 251) | `N2_provisional` |
| Z, zero weight | (49, 121) | (71, 169) | `N2_provisional` |
| Z, zero weight | - | (84, 271) | `N0`: excluded by GKMS 2016, Thm. 5.25 |

## Why the borderline cases fail

1. The relative bound assumes that the nonzero eigenvalues of S + aI can all equal their mean. For even n the shifted eigenvalues (theta + a)/2 are algebraic integers (Lemma 2.1). They need not be rational: 2K_4 + 4K_1 gives a Seidel matrix of order 12 with smallest eigenvalue -7 and the eigenvalues 2 +- sqrt(33). The integrality obstruction comes from the product over the exceptional roots: for the monic integral factor q without roots 0 and 1, q(0)q(1) is a nonzero integer. This makes eigenvalues other than two consecutive values c, c+2 expensive, and the available budget is the defect. For odd n the same holds with 2q in place of q.
2. When the budget is small, S satisfies (S+a)(S-c)(S-c-2) = 0 up to a few eigenvectors, so F0 and F1 are nearly multiples of projections.
3. F0 and F1 are integral, their diagonals add up to the odd number a, and a two-colouring of the vertices prescribes the parity of every entry. In the excluded cases with even n one of the two diagonals is small: 1 or 2 for the types U and Z, and 1, 3 or 5 for the type D (it is 5 for (9, 43), (9, 47), (11, 52), (11, 58)). An integral matrix with a small diagonal and prescribed odd entries then has too large a Frobenius norm, or too many mutually orthogonal rows, for its rank. This is a heuristic description; the inequalities are in Theorems 4.1 to 4.4.

## Limits

- These are fixed-angle bounds. They do not improve N(d) in any dimension.
- Each improvement over the relative bound is by one line. The gap to known constructions stays large in the upper range (for example 168 against 212 in dimension 40).
- At angle 1/5 the exact values 28, 40, 48 (d = 14, 16, 17) are cited, not re-certified: the verifier proves only the upper bounds 29, 41, 50.
- Not settled: 58 lines in R^27, 75 in R^30 (18 of 32 spectra are excluded, checked in `kappa_one_dimension_30`), 108 in R^34, and the two-graph cases d = 37, 41, 42.
- No semidefinite programming certificate was needed or produced. No classification of minimal forbidden switching classes at 1/7 was attempted.
- A separate audit confirmed the theorems and bounds of the first version and led to this revision. Lemma 7.3 and Proposition 7.4 were added afterwards and have not been audited. There has been no peer review.
- The literature search used web search and the full text of the main papers; it was not exhaustive.

## Verification

- `verify_equiangular.py`: 29 checks, integers and `Fraction` only. `manifest_guard` fails if a check is missing, unlisted or registered twice, or if the cases a check records are repeated or differ in number or digest from the pinned ones. In the proofs for d = 19, 23, 29, 31, 32, 36, 38, and in every table row that runs over spectra, the spectra used must also be pairwise different and equal to the set found by a second enumeration. The guard detects lost, repeated or replaced cases; it cannot detect every possible weakening of a test inside a check, which is the purpose of the mutants.
- The JSON output labels each check as source, lemma, proof, construction, external control or prior art, and lists what is quoted rather than proved.
- `mutate_equiangular.py`: 143 mutants, each required to fail first at its assigned check. They run in memory only; no temporary file is written.
- `run_r4.py`: three interpreter modes, byte-identical text and JSON, empty stderr, source hygiene of all three programs, rejection of unknown arguments. It writes `R4_RECEIPT.json` only with `--write`; `--check` compares with it.
- `sha256sum -c SHA256SUMS.txt` covers the manuscript, this report, the three programs and the receipt.
- SymPy is not installed on this machine and is not used.

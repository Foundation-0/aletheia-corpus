# Repair report: audit findings on the complete multipartite d-rigidity classification

ALETHEIA-SCOPE: pure-lean · CPU only · exact int / Fraction / modular arithmetic · zero floats · no Lean build · 2026-12-31

**All 7 blockers and all 5 warnings are resolved.** The classification itself did not change: `classify_opus62.py` is untouched and still reproduces `OPUS62_DATA.json` byte for byte.

| Final run | Result |
|---|---|
| `verify_opus62.py` | 14,907 checks, 0 failures |
| `mutate_opus62.py` | 151 mutants, 151 killed, 0 survivors, 0 crashes (previously 91) |
| `run_r4.py` | 3 modes × 2 scripts: identical stdout, empty stderr, exit code 0 |
| `run_r4.py --check` | recorded hashes match the files on disk |

These are self-checks. The repaired version has not been re-audited independently.

File names below: REPORT = `OPUS62_MULTIPARTITE_RIGIDITY_D10_13_REPORT.md`, V = `verify_opus62.py`. Mutant IDs refer to `mutate_opus62.out.txt`.

## Blockers

| # | Finding | Fix (REPORT) | Check (V) | Mutants |
|---|---|---|---|---|
| 1 | Theorem 4: field quantifier | Theorem 4, line 135: stated and proved over any field F ⊆ ℝ containing the coordinates of p and w. "The field matters", line 153, gives the counterexample over ℚ for real placements. | S7, V:939: exact dim Λ over ℚ at rational placements | C52–C58 |
| 2 | Two- and three-direction wedges overstated | line 157: two directions give α⊗β′ − α′⊗β, and the wedges span Λ_A⊗Λ_B. line 164: three directions *can* leave the split space but need not; K_{10,6,4} is the example. The table lists dim Split for nine graphs. | S7, V:944–947: Λ_A⊗Λ_B for every bipartition, dim Split, joint span | C81, C82 |
| 3 | Split-Q gap identity false for truncated D | Proposition 5, line 189: identity (a) for every sign of p and nᵢ−d−1; (b) sign and equality case; (c) comparison with sub-family splits. K_{18,11,8,2} gives 11, not 12. | S10, V:1005, with `gap_sides` (V:327) and `gap_job` (V:352): 0 failures at 156,825 centres | C107–C114 |
| 4 | Hypotheses missing in STAR necessity and in the first failure dimensions | §0 defines "reduced", the singleton reduction and size fact (F). Theorem 2, line 74, states nᵢ ≤ m explicitly. §1 item 4 and §5 limit d = 15, 16 to reduced tuples. | S11, V:1019: 568 tuples with singletons allowed; K_{3,1,1}; K_{15,6,5,4,1} | C97, C115, C116 |
| 5 | Negative-index certificates accepted | §8 states the index rule | `valid_ids` (V:293), `cert_ok` (V:309), and 12 malformed index lists that S4 (V:817) must reject | **D18, D19** (the auditor's two certificates), D20–D29, C84–C89 |
| 6 | Incomplete four-part wedge span accepted | Theorem 4 table; one choice of directions gives at most C(dim Λ,2) stresses | S7, V:940: span = stated value = full stress dimension, for all nine graphs | **C75** (the auditor's mutation), C76–C80, C83 |
| 7 | Recorded R4 hashes do not match the snapshot | §8 | `run_r4.py` hashes all five inputs before the runs and after each one; `--check` compares the record with the disk | not applicable |

**Reproduced first.** On the old verifier, the auditor's three adversarial changes all returned `RESULT: PASS`. All three are now rejected.

**Cause of blocker 7.** The old record did match the canonical files. The audit snapshot was a renamed copy. Replacing `opus62`→`mprig`, `OPUS62`→`MPRIG` and `OPUS-62`→`MPRIG` in the old scripts gives exactly the two hash prefixes the audit reports as "actual" (`f1712d55ba9e` and `152956577974`). A future audit copy has to keep the bytes unchanged, otherwise the hashes cannot match.

## Warnings

| # | Finding | Fix (REPORT) | Check (V) | Mutants |
|---|---|---|---|---|
| 1 | Truncated binomial | §0 defines D and C(x,2)₊. Theorem 1, step 6, shows D(nⱼ−p) = C(d+2−q+nⱼ,2)₊. | S6, V:889, with cases where the untruncated form is wrong | C105 |
| 2 | Lemma E: stopping and pruning | Lemma E, line 96: E1(i)–(viii) for `violating()`, E2(i)–(vi) for `find_bases()`, E4 for the producer's loops | S3, V:802, now runs a separate function `find_bases()` (V:279) | C98–C104 |
| 3 | Tautological or incomplete checks | §8 | see the next table | see the next table |
| 4 | Arbitrarily many parts | Proposition 6, line 242: 2-part extension, the three-part family of unbounded surplus, and an explicit exception with k parts in ℝ^{4k−2} for every k ≥ 3 | S8, V:953: up to 40 parts; primal rank for k = 3, 4, 5 | C117–C119 |
| 5 | Novelty and d ≥ 17 | §7 keeps every `N1_provisional` tag; §6 states Conjecture C for d ≥ 17 as open | not applicable | not applicable |

### Warning 3 in detail

| Old weakness | Now | Mutants |
|---|---|---|
| O-escape list compared with itself for d > 13 | fixed lists for d = 13–16, obtained from Lemma O rather than from the function being tested; whole-split counts fixed for every d; Lemma O checked on every exception | C90–C92 |
| Digest checked only at d = 16 | cumulative digests of the exception and certificate tables for every d | C74, D31, D32 |
| Listed bases not required to be minimal | listed bases must equal the recomputed set of minimal bases | C100, D30 |
| 1,298 rank tests covered only 1,247 distinct graphs | duplicates removed: 1,439 distinct graphs, now including q ≤ d | C105, C106 |
| Window sizes for d = 14–16 and the k = 7 row were printed or stored but never checked | all fixed and checked, with the full surplus table | C93–C96 |
| `triangle()` does not always return the literal maximum | documented, proved harmless in E1(viii), and compared with the literal maximum in S10 | – |

## Changes beyond the audit

- **Lemma O (new).** Given Maxwell and all nᵢ ≤ m, O is equivalent to P + TRI.
- **Sharper scope for blocker 4.** Without singleton reduction, the first whole-split failures are at d = 14 and are exactly K_{15,6,5,4,1} and K_{17,7,4,4,1}. The audit named only the first.
- **A draft claim that was wrong.** My first version of Proposition 5(c) covered all sub-families. S10 refuted it when the sub-family dimension d_J is below 1, so the statement now requires d_J ≥ 1. Mutant C113 guards this.
- **S7 placement check.** S7 now also confirms that the placement it uses attains the generic rank. Before, "all self-stresses" was only the generic count. Mutant C83 guards this.
- **Mutant replacements.** Some new mutants first survived, crashed, timed out or did not apply. Some were equivalent because a loop bound is not tight. I replaced or retargeted them, or made the verifier fail cleanly. The kill rule is unchanged; the per-mutant time limit went from 45 s to 120 s.

## Still open

- d ≥ 17 with all parts ≤ d is a conjecture. The producer-only evidence for d = 17–20 has not been re-checked independently.
- For 838 of the 845 exceptions with d = 14–16, the primal rank is computed modulo one prime only. With the upper bound of Theorem 2 this still gives the exact generic rank.
- Priority is not established for any `N1_provisional` item.

## Hashes of the scripts used in the final run

| File | SHA-256 (as recorded in `R4_PARITY.json`) |
|---|---|
| `classify_opus62.py` | `d00cffd6b6997a4d87589aad82cb6c1da021ffdfc1baf328cff7809855df3d53` |
| `verify_opus62.py` | `ef8c074ca9c1c2fd4ce441112cbf7b7b44c5f5d0174935cf2496fe3e3c0c30b9` |
| `mutate_opus62.py` | `1d2691b22430c907fdbf5faeb51c3f336589cc1400b952b20ab1edc922bd2aa1` |
| `run_r4.py` | `9c5976f97ef8849425ade99f4ee2ec6326fe9537601b2999c08a7fb9e8dafbb2` |
| `OPUS62_DATA.json` | `258df7f6485c4c23e780a35128955d5be0da6199b7c532fe9b98f2880dafafe4` |

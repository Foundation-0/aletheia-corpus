# Play 2 Rank 4: open conjectures report (2026-12-28)

## Outcome

- Conjecture 1.5 of arXiv:2612.37543 (formal-conjectures #12704 / PR #12705) is **proved in full** in Init-only Lean 4.37.1, with no `sorry`, no custom axioms and no `Classical.choice`.
- A stronger theorem is proved too: for every n, a legal family has Lubell weight above 1 **iff** it is F_M = {singletons of M} + {M} + {(n-1)-sets containing M} with 2 <= |M| <= n-2. Its weight is 1 + 1/C(n,|M|).
- **We are not first on the conjecture.** Two public repos already have written proofs of the maximum and equality cases (below). Do not describe this as a first proof or first resolution.

## Live issue check (read-only; nothing posted)

| Item | State | Finding |
|---|---|---|
| #12719, Erdős #388 | open | The brief's description is out of date. The problem is about equal products of consecutive integers, not factorials or divisor sums. The issue reports Lean proofs of both finiteness statements (anotb/equal-products), pending Palomar registration. I did not check those proofs. Only the classification is still open. |
| #12704 / PR #12705 | open | Statement only, ends in `sorry`. Chosen target. |
| #12714 / PR #12715 | open | Statement only, ends in `sorry`. An asymptotic statement about logarithms of Ramsey numbers. Not attempted. |
| PR search `388 OR 37543 OR 40025` | done | No merged solution. #6797 (merged) is the #388 statement. |

I put all the effort into the Lubell target because it could be settled completely. #388 and wild-matching got no new work.

## Prior claims

- Matthew-Eucaristo/math-problems, commit f0e6573856, 2026-12-26: written proof of the maximum and equality cases. Its Lean covers the arithmetic for an assumed decomposition, not families of sets.
- Infinilux/xiaoti-kuangzuo, commits cf82e18605 and aa7b21d5c5, 2026-12-27: written proof of the same, no Lean.
- LyLyTM/lubellposet-lab, 2026-12-23: exact results for n = 4, 5, 6, the general families F_T, and the second value at n = 6.
- The Ramsey value k+2 is Theorem 1.9 of the source paper.

Not found elsewhere in a limited search: the "weight above 1 iff F_M" theorem, the second value for all n >= 6, the 3 + 1/C(n,2) version, and a complete Lean proof about actual families.

## Theorems

186 named theorems are audited; 41 use no axioms, the rest only `propext` and/or `Quot.sound`. The main ones:

- `strong_lubell`, `lubell_gt_one_iff`, `lubell_famM`, `famM_injective`, `lubell_eq_max_iff`, `second_value` (n >= 6), `whole_lattice`, `weak_lubell` (the paper's Theorem 1.7), `ramsey_number` (k >= 1), `noTriple_iff_weak_order`.
- False variants refuted: `not_tighter`, `not_attained_at_three`, `lubell_le_one_of_le_three`, `triple_condition_needed`, `threshold_exact`.

## Receipts

| Check | Result |
|---|---|
| `lake build --wfail` (guarded, Lean pool) | RC=0, also from a clean copy |
| `leanchecker --fresh` | RC=0 on all 17 modules, 40 to 59 s each |
| Axiom audit | 0 `sorryAx`, 0 `Classical.choice`, 0 custom |
| Python verifier | PASS in all three modes; the n = 6 run (7,977,308 families, 50 above 1, all predicted) was done under `-I -B` only |
| Tamper suite | 24 of 24 rejected in all three modes |
| Lean/Python parity | 282 rows checked by the Lean kernel |
| Prose gate `--dupes --strict` | 0 errors, 0 warnings on README.md and PR_BODY.md |
| `SHA256SUMS` | all OK |

## Limits

- The Init-only statement uses duplicate-free lists and natural-number fractions, because the core `Rat` and `omega` depend on choice in 4.37.1.
- To check that this matches the published statement, `held_candidate/Bridge.lean` derives PR #12705's `strong_lubell` with its definition and statement copied. It compiles with no `sorry` under Lean 4.36.0 + Mathlib. That file does use `Classical.choice`, and was not checked on 4.37.1.
- Families of weight exactly 1 are not classified. The count 2^n - 2n - 2 is a remark, not a Lean theorem.
- No outside expert review.

## Recommended path

`Foundation-0/math0`: `studies/lubell-forbidden-triple-rigidity/`, using `deliverable/` as is and `PR_BODY.md` as the description. No math0 PR mentions Lubell as of today. Nothing was committed, pushed or posted. The third-party candidate is held in `held_candidate/` with a note.

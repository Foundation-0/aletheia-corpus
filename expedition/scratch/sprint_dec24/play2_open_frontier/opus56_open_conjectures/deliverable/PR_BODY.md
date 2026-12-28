## Summary

Adds `studies/lubell-forbidden-triple-rigidity/`: a complete Lean 4.37.1 proof, using only the core library, of Conjecture 1.5 in arXiv:2612.37543, and of a stronger statement that lists every family above weight 1.

## Result

The Lubell weight of a family of subsets of an n-set adds 1/C(n,k) for each member of size k. A family is legal if it leaves out the empty and full sets and has no A strictly inside B with a third member C incomparable to both.

- For n >= 4 the largest weight of a legal family is 1 + 1/C(n,2), and it is attained (`strong_lubell`).

- For every n, a legal family weighs more than 1 exactly when it consists of the one-element subsets of some M, the set M, and the (n-1)-sets containing M, with 2 <= size of M <= n-2 (`lubell_gt_one_iff`). Its weight is then 1 + 1/C(n, size of M).

- Consequences: the equality cases, the second value 1 + 1/C(n,3) for n >= 6, the maximum 3 + 1/C(n,2) when the empty and full sets are allowed, and the k-colour Ramsey number k+2.

- Four false variants are refuted in Lean: a smaller constant, n = 3, no condition on triples, and "at least 1" in place of "more than 1".

## What was known

The maximum and its equality cases already had written proofs in two public repositories, dated 26 and 27 December 2026. The Ramsey number is a theorem of the source paper. The README links and credits them. This is not a first proof of the conjecture.

The new parts, as far as a limited search on 28 December 2026 shows, are the full Lean proof about actual families, the list of all families above weight 1, the second value for general n, and the version with the empty and full sets.

## Limits

- Families of weight exactly 1 are not classified.

- The count 2^n - 2n - 2 of families above weight 1 is a remark, checked by computer for n <= 6.

- No outside expert has reviewed the proof.

## Verification

- `lake build --wfail`: exit 0.

- `leanchecker --fresh`: exit 0 on all 17 modules.

- Axioms: only `propext` and `Quot.sound`. No `sorry`, no custom axiom, no axiom of choice.

- `src/verify_independent.py --full`: all 7,977,308 legal families for n = 6 and all smaller cases match, and 282 rows are checked in Lean too.

- `src/test_tamper.py`: 24 of 24 alterations rejected.

- Both programs also pass under `python3 -I -O -B` and `python3 -I -B -W error`.

- `sha256sum -c SHA256SUMS`: every file OK.

# Lubell triple (arXiv:2612.37543): report

**Verdict: none of the three brief labels fits exactly.** Conjecture 1.5 is true but was already proved publicly, so `CONJECTURE_PROVED` must not be claimed as ours. What is new is a stronger universal theorem: the exact maximum weight of a union of k legal families, for every k and every n >= 4. The nearest label is `STRICT_IMPROVEMENT_AND_OBSTRUCTION`.

## Conjecture, verbatim
"For every n>=4, max_{legal F in 2^[n]} lambda_n(F) = 1 + binom(n,2)^{-1}." Legal: no empty or full set, and no A strictly inside B with C incomparable to both. The paper proves only 1 + 1/(n+2), plus exact values for n <= 6. The statement in formal-conjectures #12705 matches it; I found no discrepancy.

## Theorems (deliverable/LubellMulticolour/)
`Splits k F`: F splits into k legal families. `bound n k a` = k + a/C(n,2). The value theorems give both the upper bound and attainment.
- `main_value (hn : 4 ≤ n) (h2k : 2 ≤ k) (hk : k = 2 ∨ k + 3 ≤ n)`: maximum is k + 2/C(n,2). Values.lean:178
- `near_value (hn : 5 ≤ n) (h6 : n ≠ 6) (hk : k + 2 = n)`: maximum is k + 1/C(n,2). Values.lean:170
- `six_value`: n = 6, k = 4, maximum is 4 + 2/C(6,3) = 41/10. Values.lean:288
- `full_value (hn : 2 ≤ n) (hk : n ≤ k + 1)`: maximum is n - 1. Values.lean:301
- `heavy_colour`: at most two colours weigh more than 1, for any k. Upper.lean:44
- `multicolour_equality`: at k + 2/C(n,2), two colours carry F_M and F_(complement of M), all others weigh exactly 1. Upper.lean:134
- `anti_gap`: an antichain with sizes >= j that has some but not all j-sets weighs at most 1 - 1/C(n,j). Gap.lean:309
- `pair_gap`: the same gap (j = 2) for legal families with sizes in [2, n-2], and its dual. Middle.lean:161

## Prior art
- **N0 (known):** Conjecture 1.5 and its equality cases (Matthew-Eucaristo, Infinilux; also a Lean+Mathlib proof at isitsolved/lean-receipts, read but not compiled here). The list of families above weight 1 is our PR math0#439. R_k = k+2 is the source paper's.
- **N1 (possibly known in other terms):** `anti_gap`, close to LYM stability results.
- **N2 (not found in a short search, no priority claim):** the k-colour table, `heavy_colour`, `multicolour_equality`, the n = 6 exception.
- The table depends on `rigidity` from PR #439. Eight base files are copied from it and compared byte for byte with its head f8dc5e4.
- **Action for you:** the public comment on #12705 lists three earlier proofs and omits the isitsolved Lean proof. It should be corrected. I posted nothing.

## Receipts
- Clean `lake build --wfail` RC=0; `leanchecker --fresh LubellMulticolour` RC=0; `packages: []`; Lean 4.37.1.
- `AxiomAudit.lean` RC=0 on 88 theorems: 5 none, 8 [propext], 3 [Quot.sound], 72 [propext, Quot.sound]. No choice, compiler trust or sorry. [Quot.sound] alone is not on the brief's list but is a subset of an allowed set.
- New files: 85 theorems, about 1,620 lines. Base files: 168 theorems, 2,348 lines.
- `rg sorry|admit|axiom`: one hit, a heading in the base file Arith.lean ("without the axiom of choice").
- Python: RC=0 with identical output in all 3 modes. Complete search over all legal families for n = 4 (374) and n = 5 (11,479), every k.
- apros 0/0; leak scan 0 hits; SHA256SUMS 22 files, all OK, digest 202a34a8c76fdc7d2aaebc4c73deba8e55abdfdc6a88181486530fbc0d9d12d4.

## Limits
- For n >= 6 the maxima rest on the Lean proof; the complete k-colour search stops at n = 5.
- Classes of weight exactly 1 are not classified, and equality cases for k = n-2 are not described.
- No independent audit yet. Nothing was pushed, posted or committed.

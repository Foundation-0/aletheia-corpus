# LPI-152 · Strike 1 · Erdős 977 and the full-mass sum

Lean 4.36.0 checked `Erdos977OrderClass.lean` in abc-lean at `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`.
The serialized run exited 0 with no warnings or proof placeholders. See [command, SHA-256 and full output](STRIKE1_LEAN_RECEIPT.txt).
Every `#print axioms` below, including `Theorems.abc`, returned exactly `[propext, Classical.choice, Quot.sound]`.

## Checked declarations in Erdos977
Take a ≥ 2 and η > 0. Write V = aⁿ ± 1 (`plus = true` selects +), Y = n^(2−η).
- `filtered_order_bound` proves (F) for any V ∣ aᵐ−1, m > 0, Y ≥ 1, bounding the filtered log sum by τ(m)√(Y log Y log a).
- `small_mass_tendsto` gives o(n) for both signs using m = 2n and a local adaptation of abc-lean’s divisor bound.
- `radical_sq_dvd_mul_simple` proves rad(V)² ∣ V S₁(V). `simple_non_wieferich` handles every simple p > 2.
- These four results use no abc hypothesis.
- `maxPrimeFac_of_abc_two` assumes `AbcAt 2` and proves P⁺(V) > Y eventually.
- `full_mass_of_abc` assumes `FullAbc` and proves the sum of log p for p ∥ V, p > Y, divided by n tends to log a.
- `maxPrimeFac_bound` and `full_mass` discharge those assumptions with compiled `Theorems.abc`.
- `eq_G` proves n log a minus the displayed sum is o(n). `non_wieferich_mass` retains the limit with an explicit odd non-Wieferich filter.
- `erdos_977` proves P⁺(2ⁿ−1)/n → ∞. `erdos_977.variants.stewart` gives the formal-conjectures bound with c = 1.
- The last six results are unconditional in this Lean environment.

## Read-only comparison and next PR
- Atlas `117f2f70f6` has an exact match after unfolding `mersenneGreatestPrimeFactorOverN`.
- **Next PR target** is facebookresearch/atlas-lean, `library/WantedExt/NumberTheory/MersenneGreatestPrimeFactorErdosProblem977Wanted.lean`, `mersenneGreatestPrimeFactorOverN_holds`. Closing it requires making the abc-lean imports available there.
- google-deepmind/formal-conjectures `60dd030`, `FormalConjectures/ErdosProblems/977.lean`, matches both solved power statements. The main one already links a proof.
- Foundation-0/math0 `e5a2b33` has the factorial variant in `studies/abc-erdos-closures`. No matching open power or (G) statement was found.

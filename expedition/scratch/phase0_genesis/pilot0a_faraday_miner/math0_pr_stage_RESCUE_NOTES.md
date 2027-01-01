Both tool names resolve to the expected Elan binaries, and the guarded version check reports Lean 4.37.1. The contraction factor has a denominator of two, so I’ll track a common scale explicitly. That keeps the quadratic arithmetic exact through every iterate.

---

The independent-set proof now compiles for arbitrary ring sizes and set sizes. It constructs the new set, proves that the move preserves cardinality and independence, and derives the minimum inequality for `T`. The strict minimum and both maximum witnesses also compile on a five-site ring.

---

Lean now checks the exact siphon transfer and the first time the orbit becomes periodic. For the quadratic orbit, the recurrence \(s_{n+2}=2s_n-3s_{n+1}\) keeps one fixed denominator for all time. The proof that each displacement stays positive and strictly decreases has compiled. I’m checking the three flow steps against that recurrence.

---

The rational proof now covers a different positive denominator at each site. It checks the local rule by cross multiplication and proves that one common scale works for every iterate. The resource guard has temporarily held the next Lean run because available memory dipped below 12 GiB. I’ll keep the guard in place and continue with the other checks.

---

The guarded Lean run resumed and passed. The seven-site proof now rules out a periodic tail from every starting time, including for the explicit vector with denominator eight. The copied Python verifier also passed all three modes with identical output, empty stderr and zero bare assertions.

---

The first combined build and fresh kernel replay passed. I’ve since added proofs that every coordinate’s displacement contracts after three steps and that no later state can equal an earlier one even after a rotation. I’ll rerun the full verification on the final source.
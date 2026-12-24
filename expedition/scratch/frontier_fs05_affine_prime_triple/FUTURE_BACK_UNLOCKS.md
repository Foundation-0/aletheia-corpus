# FS-05 — FUTURE_BACK_UNLOCKS

What this wave leaves behind that later waves can pick up, separated by proof status.

## Unconditional assets proved this wave [UC]

1. **Admissibility theorem for (+1)-triples.** Every triple (at+1, bt+1, ct+1) with positive
   integer slopes is admissible: ν_2 ≤ 1, ν_3 ≤ 2, ν_p ≤ 3 < p for p ≥ 5. Sharp boundary:
   (2t+1, 2t+3, 2t+5) has ν_3 = 3. Reusable for any excess whose skeleton reduces to such a triple.
2. **Not-Carmichael obstruction.** (6t+1)(8t+1)(12t+1) is not Carmichael whenever 6t+1 is prime:
   288t²+108t+13 ≡ 1 (mod 3) blocks Korselt at 6t+1. Exact operator separating (6,8,12) from Chernick (6,12,18).
   Transfers to any triple whose product minus one has a fixed nonzero residue against a factor−1.
3. **Exact singular series with certified tail.** S(6,8,12) = 8·(9/4)·∏_{p≥5} p²(p−3)/(p−1)³,
   rational partial product to p ≤ 100000, tail deficit 3/(P−1)+1/(P−1)², S ∈ [11.4326789,
   11.4330219]. The method (exact Fraction product + integral deficit bound) is template-ready
   for any admissible affine tuple.
4. **Fixed-point integer Darboux machinery.** Rigorous rational bounds on ∫ dt/∏ln(a_i t+1) with
   directed-rounding fixed-point atanh and certified tail, zero floats, ~1 s per checkpoint.
   Reusable for Bateman–Horn comparisons on any affine prime tuple.
5. **parameter_iff regression suite.** 119 (gap), 143 (not, 49=7²), 839 (second gap); sweep
   [12,10^6] with 0 mismatches, 279 exceptions. Any proposed classifier/cover must pass this
   truth table. Counts t≤10^6 = 3556; extension t≤10^7 = 22940, n≤10^8 = 11234.

## Conditional targets [COND] — named open problems, NOT proved

- **Infinitude** of t with 6t+1, 8t+1, 12t+1 all prime (Dickson 1904 specialization; Bateman–Horn
  1962). The kill gate "extend the count to 10^8" is met numerically (11234 hits) but a count is
  not an infinitude proof. No effective asymptotic is claimed.
- **Hardy–Littlewood asymptotic** count ~ S·T/(ln T)³ with the integral refinement; observed/
  predicted ratio interval 0.9953–0.9980 at T=10^6, 0.9989–1.0014 at T=10^7, but convergence is empirical, not a theorem.

## Open geometric / classification work [MS] — out of scope this wave

- **General-excess E classifier.** Only m=16 is in T⁰. Deriving the reduced affine skeleton for
  E = 2,4,6,...,32 (and which excesses yield Carmichael-type vs box-factorization families) needs
  the general-m geometric classifier. The admissibility theorem says no (+1)-triple is killed by
  residues, so the obstruction pattern, when present, is always a Dickson-type [COND] question.
- **Kurz Conj. 1–2 m=11/13 clauses** (noted open in mgpai22 PROGRESS.md). Same arithmetic machinery
  (factor multiplicities, CRT, local densities) applies once the geometric input is supplied.
- **k-tuple / hypercube excess extensions.** Longer affine tuples from higher-dimensional excess;
  local-density + singular-series machinery transfers verbatim, infinitude stays generalized
  Dickson [COND].

## Suggested next strikes

- Ship the admissibility theorem + not-Carmichael obstruction as a standalone Pure-Init Lean
  lemma package (kernel-checked, [] axioms) — the arithmetic is decide-able and small.
- Propose to mgpai22/math a small-spectrum equivalence lemma with 119/143/839 regression tests.
- Reuse the fixed-point Darboux verifier for the next admissible affine tuple in the corpus
  (odd-polygon cyclotomic values, other excess branches) to build a singular-series table.
- Do NOT propose any cover/filter failing the 119 truth table; do NOT claim infinitude from counts.
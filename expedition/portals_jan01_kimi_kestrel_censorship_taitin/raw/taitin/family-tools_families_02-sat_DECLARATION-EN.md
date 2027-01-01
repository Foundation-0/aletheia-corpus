# SAT family — closure map and one working tool (solution, not experiment)

Date: 2026-12-30.

## 1. Declaration (written before any result, then frozen)

- **Question (γ, goal):** Can one tool close the whole SAT family —
  every cell either routed to its polynomial island or solved exactly
  by the general engine — with every answer verified against brute
  force where brute force can reach?
- **Inclination (μ):** toward completion: classify first (Schaefer's
  dichotomy names the tractable islands), route each instance to the
  cheapest exact route, and only then spend search.
- **Archive (A):** prior work: random/planted 3-SAT door
  (alpha 5-6 for median S near 10, lognormal median mu/sqrt(1+CV^2)
  from exact conditional moments, circles 6/6b), deficiency range
  SAT/UNSAT, real-solver inclination. Those cells are already asked;
  this work starts from the unasked ones.
- **Reference / denominator (π):** brute-force enumeration over all
  2^n assignments for n at most 16; exact counts and optima from it.
- **Factor that moves:** the cell of the family (one cell at a time).
- **Factors held fixed:** exactness (no approximation anywhere),
  verification route, seeds declared below, Python 3.12 stdlib only.
- **Line type:** exactness gate, δmax = 0 for every correctness cell.
- **δmax:** 0. Any mismatch against brute force is a loss, reported.
- **Verification (V):** independent brute force; every returned model
  re-checked clause by clause; every UNSAT at small n confirmed by
  enumeration; MUS minimality re-checked by removing each clause.
- **Control:** a deliberately corrupted clause set (one literal flipped
  in the data itself) must change the count, and V must see the change;
  a planted satisfiable instance must be solved, a pigeonhole instance
  must be UNSAT.
- **Cells, unasked first:** (1) 2-SAT, (2) Horn, (3) dual-Horn,
  (4) renamable Horn, (5) XOR-SAT / affine, (6) Schaefer classification
  of an instance, (7) exact counting #SAT, (8) enumeration AllSAT,
  (9) weighted MaxSAT with hard clauses, (10) MUS explanation,
  (11) backbone, (12) lexicographically smallest model,
  (13) entailment and equivalence, (14) exact uniform sampling,
  (15) assumptions. Then the asked cells re-entered through the tool:
  (16) general CNF / 3-SAT exact solving, (17) door prediction for
  planted 3-SAT (exact conditional mean, CV, lognormal median),
  (18) structured instances (pigeonhole, graph colouring).
- **Sizes and seeds:** brute-force cells n in 6..14, at least 200
  instances per cell, seeds 71000000 + cell*100000 + rep. Tractable
  islands also at n=300, m=1200, timed. General engine: random 3-SAT
  n=40 alpha=4.26, 20 instances, timed. Door: planted n=28,
  alpha in {4.26, 5}, 200 cases each, fresh seeds 72000000+.
- **Predictions:** P1 [open as implementation] every cell matches
  brute force exactly, δ=0. P2 [open] each tractable island at n=300
  solves in under 1 second through its polynomial route, not search.
  P3 [open] general engine solves all 20 random n=40 threshold
  instances, median under 5 seconds each. P4 [known from circle 6b,
  fresh seeds] planted door median S within a factor 2 of the
  lognormal prediction at both alphas. P5 [known] control: flipped
  literal changes the count and V catches it; pigeonhole UNSAT.
- **Losing condition:** any brute-force mismatch, any island routed
  to search or over its time line, any threshold instance unsolved,
  or a door median outside factor 2 — each reported as a loss in the
  report, not repaired silently. Censored cases (timeouts) count as
  censored_fraction beside δ, never dropped.

---

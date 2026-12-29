# Open conjectures wave 2: report (2026-12-28)

STATUS: COMPLETE for the proof and its Lean certificate.
NOT MET: the brief's premise that the target was still open (`N0`). It is false for both targets.

## Prior claims (found by GitHub code search during this run)
- Target A, Question 7.1: three public written answers, same size-6 pair.
  - Caleshu/math-conjectures `ResearchNotes/CycleWilfNontrivial.md`, 2026-12-21, same rule and map.
  - blakestone-x/math `Cycle-Wilf-Equivalence/...-4415/theorem.md`, 2026-12-22, counting proof, more fixed points.
  - Matthew-Eucaristo/math-problems `problems/cycle-reflection`, 2026-12-26, more general; its Lean covers only
    the local rank reversal, by its own text.
  - the-omega-institute/trureturing issue 46276 (open) plans a Mathlib formalization of the same pair.
- Target B, Conjecture 5.11: the first and third of these repos also list proofs. Not reviewed here.
- No complete Lean proof of A was found. The search was limited, so do not claim priority.
- formal-conjectures issue 12708 and PR 12709 were open with no comments when checked.

## Target: A (no pivot)
A neither failed at n = 11 nor reduced to a known symmetry. Pivoting to B would not have restored `N0`.
Witness (0-based one-line): sigma = 0,2,3,5,1,4 and tau = 0,2,5,1,3,4.

## Proof outline
1. sigma = 1 + c and tau = 1 + rc(c), with c a single cycle and the fixed point smallest.
2. Call x active in pi if some smaller entry lies in another cycle. pi contains 1 + c exactly when the active
   entries of one cycle contain c.
3. phi conjugates pi by the map reversing the active entries inside each cycle. Cycle sets do not change, so phi is
   an involution. It exchanges containment of 1 + c and 1 + rc(c), for every n.
4. rc moves the fixed point to the top, and rc(c) is neither c nor its inverse, so the pair is nontrivial.

## Lean (4.37.1, Init only, no packages)
- Main: `nontrivial_equivalence`. Also `nontrivial_equivalence_sets`, `cav_plus_rc` (every single cycle c),
  `nontrivial_every_size` (every k >= 6), `witness_values`, `isCard_cav`, `IsCard.unique`.
- 7 modules, 317 declarations, 159 theorems (115 named), plus 9 compiler `_unsafe_rec` copies among the 317.
- Axioms over all declarations: [propext, Quot.sound]. The audit also fails on any import outside Init.
- `lake build --wfail` rc 0, audit rc 0, `leanchecker --fresh CycleWilf` rc 0 in 35 s including any queue wait.
  All three were repeated in an isolated copy with rc 0.
- The definitions were matched to PR 12709 by reading. No Lean bridge to the Mathlib statement was built.
  `ncard` is replaced by `cav`, proved to be the exact size of the avoiding set.

## Independent checks
- Python, n <= 8, all 24 five-cycles: phi is an involution and exchanges containment on every permutation. The
  first-return rule equals literal deletion for all n <= 6. No nontrivial c exists on 4 or fewer entries.
- C++, from the definition, without the bijection. Avoiders of sigma = avoiders of tau:
  n=7 5003; n=8 39435; n=9 345228; n=10 3305832; n=11 34229403 (of 39916800).

## Hygiene
- Prose gate 0/0. SHA256SUMS verifies. `.lake` removed. Nothing committed, pushed or posted.
- The guard command in the brief needs `--exec` before `--pool lean`; without it the guard rejects the call.

## Open choice for the owner
- Any PR should be described as a Lean formalization with the earlier answers credited, as the README does.

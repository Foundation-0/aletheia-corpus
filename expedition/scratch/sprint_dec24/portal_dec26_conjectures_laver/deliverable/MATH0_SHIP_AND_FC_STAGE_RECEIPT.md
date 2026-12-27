# Ship and Stage Receipt
## Foundation-0/math0 PR
- URL: https://github.com/Foundation-0/math0/pull/364
- Commit: `431cd59821e179245046fdebe5c3b6b460971516`
- Files: 104, SHA256SUMS entries: 103, verify exit 0
- apros gate pre-post: 0/0, live readback: 0/0
## google-deepmind/formal-conjectures upstream (staging prep only, no PR opened)
Repo policy: only open conjecture statements accepted; solved problems out of scope; proofs over 25-50 lines must be hosted externally via `formal_proof` + Palomar registry.
### 1. Continuants (MathOverflow 487169)
- Target: `FormalConjectures/Mathoverflow/487169.lean`
- Conflict: YES, PR #12502 (OPEN) already adds this file with `sorry`
- Ours proves 6 theorems; upstream PR only states them
### 2. Franel valuations (MathOverflow 496222)
- Target: `FormalConjectures/Mathoverflow/496222.lean`
- Conflict: YES, PR #12529 (OPEN) already adds this file with `sorry`
- Ours proves 9 theorems; upstream PR only states them
### 3. Polygonal screening (OEIS A255916)
- Target: `FormalConjectures/OEIS/255916.lean` (already on main)
- Conflict: NO open PR; Issue #9678 (OPEN) reports conjectures "very likely false"
- Ours proves `optimum_5 = 40`, `optimum_7 = 25`
### Recommendation
Do not open a 3rd-party PR. Wait for PRs #12502 and #12529 to merge, then submit Palomar entries and update upstream files with `@[category research solved]` + `formal_proof` links. For A255916, comment on Issue #9678.
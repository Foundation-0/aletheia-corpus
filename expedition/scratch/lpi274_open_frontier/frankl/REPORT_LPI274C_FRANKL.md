# LPI-274C | Frankl union-closed sets | final report | 2026-12-21

## Verdict
- Frankl's conjecture is **not** advanced here. No new universal constant, no new n or |F| range, no new FC(k,m) value.
- **Overall tag: N1.** Two items were scoped as N2 candidates. I do not claim N2 for either (reasons in sections 1 and 2).

## 1. Half-tight families, empty set allowed (tag N1; N2 not claimed)
Tight means max_x |{S in F : x in S}| = |F|/2, with F union-closed, empty set and [n] in F.
- Complete engine runs (`work/tight.cpp`) for n=6 (min size >=1), n=7 (>=1), n=8 (>=2, all nonempty members).
  Class counts up to relabeling: 11, 15, 7. Reruns of n=6,7,8 with min size >=2 also exited 0.
- n=8 with a singleton {x}: S -> S+{x} forces freq(x) >= half, so tightness gives F = F' x {0,{x}} with F' tight on 7 points.
  This adds 15 classes, so n=8 has 7 + 15 = 22 = p(8) classes in all.
- **Pattern:** every tight family is the set of all unions of blocks of a partition of [n], and every partition occurs.
  Counts are the partition numbers p(6), p(7), p(8) = 11, 15, 22. With min size >=3 on 8 points: only 8, 3+5, 4+4.
- Why not N2: from memory, this is the equality case Poonen conjectured in 1992 (tight implies power set after merging
  twins). The audit file does not mention that conjecture, and web search was not allowed, so I could not check whether
  n=8 is already published. The n<=7 cases are filterable from Brinkmann-Deklerck.
- Trust: the n=8 completeness claim rests on the C++ engine alone. Lean and Python check the seven listed families, not
  that the list is complete. Python brute force independently confirms completeness for n=3,4 (all) and n=5 (min >=3).

## 2. f_min(n,3): empty set absent, every |S| >= 3 (tag N1; priority not audited)
- 11/16, 13/21, 19/33, 40/73 are all the same family: **every** S with |S| >= 3. For all n:
  |F| = 2^n - 1 - n - C(n,2), each frequency = 2^(n-1) - n, so
  **f_min(n,3) <= (2^(n-1) - n) / (2^n - 1 - n - C(n,2))**, which tends to 1/2.
- The general-k version is sum_{j>=k-1} C(n-1,j) / sum_{j>=k} C(n,j). It is elementary counting, not a deep construction.
- Exact optimality status:
  | n | value | status |
  |---|---|---|
  | 5 | 11/16 | engine finished, and independent Python brute force (4945 families) |
  | 6 | 13/21 | engine finished (C++ only) |
  | 7 | 19/33 | engine finished (C++ only) |
  | 8 | 40/73 | **upper bound only.** 330 s run timed out (exit 124); nothing better found, optimality NOT proved |
- Optimality for all n would be at least as hard as Frankl: a counterexample, after taking powers, blowing up points and
  dropping the empty set, would beat the formula. So the all-n statement is only a conjecture here.
- The audit file did not search for this quantity. Treat novelty as unknown.

## 3. Lean 4 file `FranklUnionClosed.lean` (tag N1)
No import, no sorry, no axiom declaration. `#print axioms` reports no axioms for each listed theorem.
- `weighted_averaging`, `poonen_sufficiency`: a local weight certificate on [m] gives an abundant weighted element in every
  union-closed family on [m]+[k], for all k. Sufficiency direction only.
- `size1_FC`, `size2_FC`: a 1-set or 2-set member forces an abundant element in it, for every number of extra points.
- `cert_sound`: verified branch-and-bound checker (weights, cost flow, decision tree).
- `fc_123_124_134`, `fc_123_124_125`, `fc_123_134_125`, `fc_134_234_125`: FC certificates on 4 and 5 points.
- `layer_uc`, `layer_card`, `layer_freq`, `triple_layer_all_n`, `triple_layer_values`: the section 2 family for all n.
- `tight8_1..7`: the seven n=8 families are union-closed, exactly half in every element, min nonempty size >= 2.
- Sets are (mask, Bits k) pairs. Core `Nat.lor` and `Nat.testBit` depend on Classical.choice, so the file defines `lor` and
  `bit`; `lor_spec5` checks them against each other on all 5-point masks.

### Requested but NOT delivered in Lean
- Only 4 of the 10 minimal triple families in `work/n.txt` are Lean-certified. The other six are not:
  - 6 points: 134 125 126 | 234 135 126 | 245 345 126 136. Certificates exist (5621, 3793, 1567 nodes) but the kernel check hit
    a 45 s cap.
  - 7 points: 145 136 127 | 245 345 136 127 | 125 345 346 127. Trees have 185k to 261k nodes; not attempted in Lean.
  - For these six the evidence is the C++ engine only. The FC thresholds themselves are N0.
- Minimality of the FC families and lower bounds on f_min are not proved in Lean.

## 4. Receipts
- Lean 4.37.1: rc=0; 22 of 22 output lines read `does not depend on any axioms` (one per guarded theorem).
- R4: modes `-I -B`, `-I -O -B`, `-I -B -W error`: byte-identical stdout = True, last line `ALL PASS`,
  sha256 020dbe00160c9cc6b766638e85ed70bdce1d67b7da2950618650ce386deb49a6

Reproduce: `~/.elan/bin/lean FranklUnionClosed.lean` and `python3 -I -B probe_frankl_open.py`.
Lean generator: `work/build.py`, `work/head.lean`, `work/mid.lean`, `work/cert2.cpp`.

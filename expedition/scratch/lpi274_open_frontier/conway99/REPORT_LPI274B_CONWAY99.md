# LPI274B: Conway 99-graph, srg(99,14,1,2): exact obstruction probe

**Bottom line: N1. No new obstruction, no new exclusion, no construction. The problem is still open.**

## Lean: `Conway99Obstructions.lean` (zero imports, Lean 4.37.1)
RC=0 with no output. 0 `sorry`, 0 `axiom` declarations, 35 `#guard_msgs in #print axioms` guards, all printing "does not depend on any axioms".
- Bose-Mesner: `A^2 + A - 12I = 2J`, `77E_3 = 44I + 11A - 2J`, `63E_-4 = 27I - 9A + J`, plus idempotence, orthogonality, `AE = theta E`, resolution of I, traces 54 and 44.
- **Correction to the brief:** `77E_-4 = 33I - 11A - 2J` is false. The true J coefficient is `+11/9`; cleared form `693E_-4 = 297I - 99A + 11J`.
- `19602 L^+ = 1485I + 99A - 29J`; `R_adj = 14/99`, `R_nonadj = 5/33`; Foster `693 R_adj = 98`; Kirchhoff index 728.
- `tr A^3..5 = 1386, 54054, 505890`; triangles 231, C4 2079, C5 41580.
- Subconstituent Bijection Theorem, proved for every lambda=1, mu=2 graph on an abstract vertex type:
  - `Gamma(v)` is a perfect matching; the label map `Delta(v)` -> non-edges of `Gamma(v)` is injective and surjective (84 = C(14,2) - 7).
  - H1 has exactly one neighbour per label; each H1 edge's triangle apex is its shared label, so H1 is triangle-free.
  - Every H2 triangle lies inside `Delta(v)`; an automorphism fixing `v` and both labels of `u` fixes `u`.
- Kernel-checked arithmetic (`decide`):
  - `Spec Delta(v) = 12^1 3^40 0^7 (-2)^6 (-4)^30` (trace identities).
  - Fix law `f0 = 1 + 2e^2`; srg(1+2e^2,2e,1,2) infeasible for e = 3..6.
  - No prime 13 <= p < 100 divides |Aut|; survivor tables for p = 3, 5, 7, 11; 78 involution pairs.
- **Limits:** `tr(PA) = f1` and the step from the bijection to cardinality 84 are argued in docstrings, not mechanized. The screens are checked computations on those formulas.

## Python: `probe_conway99_obstructions.py` (int/Fraction only, no floats, no assert statements)
- 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`): all exit 0, stdout byte-identical, SHA-256 `8625a19a92749a2315cbac88352277bf30c1c8650d7606e1cfdb3cc168556fa1`. 2733248 checks pass.
- Krein: all 8 nontrivial `q_ij^k > 0` (smallest 649/49), so no vanishing-Krein equation. Absolute bound holds.
- Test beds srg(9,4,1,2) and srg(243,22,1,2) (ternary Golay coset graph, built and verified): every Delta law brute-forced at every vertex. The 243-graph Delta spectrum `20,4^110,0^11,(-2)^10,(-5)^88` matches the family formula.
- In the 243-graph, H1 is always 55 disjoint "short" 4-cycles (2x2 rook squares). This is a hint, not a constraint on 99.

## Derived structure of Delta(v) for srg(99,14,1,2)
Label u in `Delta(v)` by its non-edge {a,b} of `Gamma(v)`; a' is the mate of a.
- 504 Delta edges = 84 H1 (shared label) + 420 H2 (disjoint labels). H2 is 140 edge-disjoint triangles; the 231 triangles split 7 + 0 + 84 + 140.
- Label law (from `NC = 2J - N - BN`): among u's neighbours, labels a, b, a', b' each appear once; each of the other 10 labels appears exactly twice.
- So 7 perfect matchings join label-a and label-a' vertices: a second 2-regular multigraph factor `K` beside H1.
- The 2-path identity `132 = 10 + 20 + 2*51` and the Delta spectrum (forced by `NN^T = J - B + 11I`) are consistent: no contradiction.

## Automorphism screen (characters, Ramanujan-sum multiplicities, fix law)
- p >= 13 excluded, an elementary rederivation via the 84-bijection. Survivors: p = 11 only (0,11); p = 7 (1,0), (1,49); p = 5 f0 = 9 (Fix is srg(9,4,1,2)) with f1 in {10,45,80}; p = 3 f0 in {0,3}, 9 pairs; p = 2, 78 pairs.
- The literature (Behbahani-Lam, Makhnev-Minakova) excludes 5, 7 and 11 with further arguments I did not re-derive.
- Orders 4, 6, 9: 1087, 840, 5 configurations survive; order 9 is forced fixed-point-free. None excluded.

## Novelty classification
- **N0 (classical):** spectrum, projectors, Krein/absolute bounds, cycle counts, the 7K2 local graph, the Delta spectrum, character screens, the p >= 13 exclusion.
- **N1 (this work):** zero-axiom standalone Lean proofs of the Bose-Mesner identities and of the Subconstituent Bijection plus H1/H2 theorems for all lambda=1, mu=2 graphs; the explicit label law and K factor; exact survivor tables. Likely known to specialists; literature not checked (no web access).
- **N2: NOT achieved.** Nothing new is ruled out and no graph is built. Prime orders 2, 3, 5, 7, 11 and orders 4, 6, 9 all pass my screens.

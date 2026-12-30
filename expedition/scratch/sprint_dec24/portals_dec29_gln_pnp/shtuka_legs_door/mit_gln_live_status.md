# Live MIT GLN Verification Status (fetched 2026-12-29T13:08Z)

Source: `https://math.mit.edu/~drew/gln/` (Andrew V. Sutherland)
Snapshot saved: `shtuka_legs_door/mit_gln_live_snapshot.html` (25,696 bytes)

## Page timestamp
**Page last updated 2026-12-29 06:34 UTC.**
Summary line (verbatim): *"4 of 8 checks passed; 2 still running (comparator and Lean paranoid); 2 gave no verdict (the export is too large for con-ron). Nothing has been rejected."*

## Verification table (8 checks) — exact statuses
| Check | Status |
| --- | --- |
| Challenge export | pass exit 0, 28 Dec 19:19 UTC |
| comparator | **running** |
| con-leche --compare | pass exit 0, 28 Dec 19:29 UTC |
| con-ron --compare | no verdict: the export is too large for con-ron, exit 2, 28 Dec 19:29 UTC |
| Lean paranoid | **running** |
| nanoda | pass exit 0, 28 Dec 21:01 UTC |
| con-leche | pass exit 0, 28 Dec 19:29 UTC |
| con-ron | no verdict: the export is too large for con-ron, exit 2, 28 Dec 19:29 UTC |

Tally: 4 PASS (challenge export, con-leche --compare, nanoda, con-leche) · 2 RUNNING (comparator, Lean paranoid) · 2 NO VERDICT (con-ron --compare, con-ron). 0 rejected.

## Challenge theorem table (Results module, 29 theorems)
Line-of-Challenge.lean references (from live page table 0):
- Results.words L37,621 · Results.cusp_forms_are_covers L37,627 · Results.ramanujan_selberg L37,630
- Results.riemann_hypothesis_standard_and_pairs L37,634 · Results.base_change_induction_strong_artin L37,639
- Results.purity_and_riemann_hypothesis L37,643 · Results.eigenvalue_one_quarter_implies_artin L37,647
- Results.cusp_forms_equiv_irreducible_representations L37,650 · Results.functoriality_all_representations L37,658
- Results.galois_to_automorphic L37,661 · Results.riemann_hypothesis_automorphic_and_sato_tate L37,664
- Results.automorphic_to_galois L37,672 · Results.arithmetic_representations_de_rham L37,677
- Results.weight_monodromy_theorem L37,681 · Results.artin_type_implies_artin L37,684
- Results.weights_zero_one_iff_abelian_varieties L37,686 · Results.hasse_weil_smooth_proper L37,692
- Results.section_conjecture_theorem L37,699 · Results.p_curvature_theorem L37,725
- Results.ramanujan L37,730 · Results.riemannForMotives L37,732 · Results.automorphyOfMotives L37,734
- Results.grandRiemann L37,736 · Results.eigenvalueOneQuarter L37,738 · Results.points_are_zeros_definition L37,753
- Results.shtukas_definition L37,755 · Results.periodRings L37,757 · Results.arthurForm L37,770
- Results.genericTempered L37,775

## Export hashes (SHA-256, from live page)
- solution export (Results-solution.ndjson.zst): compressed `257599ce1ff67123c6f83d8e811325f8a4a8e78fc0b979e37ea6f631adcb9594`; uncompressed `c3072ccce91fe4e6e9cd4019a5508ec39d721cca6058f24f0f20f2fb586dc5c7` (12.2 GB compressed / 99.7 GB uncompressed; 3,858 theorems, 2,314,919 declarations)
- challenge export (Results-challenge.ndjson): uncompressed `8877c7ea795aab5af1b892d4075718b2ac6d5c36be3914a2c45814faa4363803` (1.08 GB; to be posted when check machine finishes)

Note: Live page fetched fresh; statuses reflect the 2026-12-29 06:34 UTC page update.

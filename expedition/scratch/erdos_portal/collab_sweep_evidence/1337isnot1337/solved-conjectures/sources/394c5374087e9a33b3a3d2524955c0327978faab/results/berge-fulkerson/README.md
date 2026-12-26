# Berge–Fulkerson conjecture

**Status:** Partial result on an open problem.

**Lean status:** none.

Four packed matchings in the doubled graph can be completed using a copy-disjoint, parity-balanced forest of alternating switches. A minimum-cost certificate for compatible rectangles and a parity test for synchronizing provisional switch colors are included. The full conjecture remains open.

[Proof and direct audit](PROOF.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/297)

[Matching alternatives for competing ports](PORT-MATCHING.md) finds a minimum-cost repair within a supplied rectangle system and gives a barrier for larger all-or-none matching gadgets.

[Optional multiway optimization](SWITCH-FOREST-OPTIMIZATION.md) finds or rules out a minimum-cost compatible repair on a supplied incidence forest.

[Pentad projections and even defects](PENTAD-DEFECTS.md) applies to a supplied cover and characterizes the defect paths in every complementary factor.

[Symplectic flow relabeling](SYMPLECTIC-FLOW.md) decides when a supplied binary flow gives six matchings and proves a sufficient condition using the span of its local planes.

[Prescribed-cycle completion](CYCLE-COMPLETION.md). Prescribed cycles can be completed exactly by a common radical and prefix tests; every perfect matching of a non-3-edge-colorable graph has label span at least three.

[Universal boundary replacement](UNIVERSAL-BOUNDARY.md). Exact parity-preserving extensions at arbitrary arity.

[Extending two given matchings](PRESCRIBED-PAIR.md) is NP-complete even when their symmetric difference is one circuit, a proper three-edge-coloring is supplied, and girth and cyclic edge-connectivity exceed any prescribed constant. Doubling the color classes gives an unrestricted cover. The [review](PRESCRIBED-PAIR-AUDIT.md) explains the distinction and the fixed-parameter construction.

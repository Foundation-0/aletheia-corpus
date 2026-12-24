# RECEIPT LPI-283-G4: square energy of cones and joins

**Verdict:** both open cone/join questions are proved (paper proofs). The conjecture for all connected graphs is not addressed.

**Theorems**
- A/B: s^- >= n-1 for every cone and every join; equality iff star or K_n.
- C: s^- >= n for every join with no dominating vertex; strict unless G is a cograph; sharp at C4.
- D: min(s^+, s^-) >= n-k if V splits into k cones and any number of joins as in C.

**Novelty:** A is N0 (Zhang, arXiv:2409.15504, Cor. 1.11). The bound in B is N0 if arXiv:2607.18031 is correct (claims the full conjecture; not checked, not used). C and D are N1: not found in the sources read; no full literature review.

**Dependencies:** Theorems 5 and 6 of REPORT_SQUARE_ENERGY.md; Zhang for the equality case of A.

**Extremal cases:** C4 is the only equality case of C for n <= 8 (exact, exhaustive). For n = 5..8 the least value is at 2K1 v (K1 + K_{n-3}). Neither is proved for all n.

**Verifier:** 35576 checks pass; tampers rejected 12/12, each for the intended reason; zero bare asserts.
- verifier SHA-256: dd9e9d9405e518c0102d4d6b3deb749f7ae869279b7e5a6e34818d20fdec4b3f
- stdout SHA-256, identical in all 3 R4 modes: 5b703d434d9f6206d6ffb4b848c0ee14f85ca2ab68805d0926d21d0dc8aef52b

**Lean:** compiles, exit 0, zero `sorry`; axioms propext, Classical.choice, Quot.sound only.
- Compiled with Lean 4.36.0 and the prebuilt Mathlib in expedition/worktrees/upstream_lean-stochastic-thermodynamics. math0 pins 4.33.1; no Mathlib build was found there, so it was not tested on that version.
- Scope: scalar inequalities and induction arithmetic only. Graphs, spectra and the structure lemma are not formalized.
- SHA-256: 70e6d7afc1510b8e521d7a4ecb9ea01175aa934ef31ca686c07c03709e4a2195

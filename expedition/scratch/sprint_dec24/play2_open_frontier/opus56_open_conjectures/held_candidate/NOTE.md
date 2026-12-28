HELD. Not posted anywhere. For PI review only.

Bridge.lean derives `Arxiv.«2612.37543».strong_lubell`, with the definition of `Legal` and the
statement copied from google-deepmind/formal-conjectures PR 12705, from the Init-only modules
Arith, Sets, LYM, Cost, Layers, Rigidity and Main in ../deliverable.

Checked with Lean 4.36.0 and prebuilt Mathlib fc4f59e577fe: no errors, no sorry, axioms propext,
Classical.choice, Quot.sound (Mathlib uses choice; the Init-only modules do not). The Init-only
modules compile unchanged under 4.36.0. Not checked against Mathlib for 4.37.1.

Before any external post: credit Matthew-Eucaristo/math-problems (2026-12-26) and
Infinilux/xiaoti-kuangzuo (2026-12-27), who have written proofs of the same conjecture; and
formal-conjectures does not accept long proofs in the repository, so it would need an external link.

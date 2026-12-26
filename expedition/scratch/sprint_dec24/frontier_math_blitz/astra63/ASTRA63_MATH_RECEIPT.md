# Astra63 mathematics receipt · 2026-12-26

Proved the $k=3$ case of Taletskii’s comparison, with equality exactly for cubic graphs.
For every nonnegative demand vector bounded by three, the count ratio is at most
$(11/9)^{2|E|-\sum_v r_v}$. The threshold three is sharp in both formulations.
Taletskii proved $k=1,2$. Jalil supplied the negative family for every $k\ge4$.
Historical priority stays N0. The bounded search found no prior proof at three.

- `TARGET_SELECTION.md` records the sources, exclusions and exact dependency pins.
- `FRONTIER_THEOREM_ASTRA63.md` gives the proof, SOP-27 analysis and census.
- `FrontierTheoremAstra63.lean` includes `Astra63.taletskii_threshold` and `Astra63.demand_bound`.
- Direct Lean 4.33.1 passed with warnings as errors using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- Ten axiom checks returned only `propext`, `Classical.choice` and `Quot.sound`. Zero proof holes.
- `verify_theorem_oracle.py` passed `python3 -I -B`, `-I -O -B` and `-I -B -W error` with identical output.
- No bare assertions or floating-point arithmetic. Mutating the rate to $6/5$ failed under optimization.
- The separate exact Python census certifies minimum uniform order eight. The cutoff proofs are in Lean.
- CPU only, CUDA disabled. No GPU, Lake build, fresh replay, push or Claude invocation.
- Coordinator checks pending are `lake build` and `leanchecker --fresh`.
- Verify these five files with `sha256sum -c SHA256SUMS`.

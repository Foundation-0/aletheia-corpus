<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# CLAIMS

| ID | Claim | Tag | Evidence | Caveat |
|---|---|---|---|---|
| C-01 | The Collatz Conjecture is **not** claimed solved or proved by this repository. | `open-conjecture` | whole repo | — |
| C-02 | 125 audited declarations in `lean/` (74 headline theorems, 21 witnesses, 23 adversarial refutations, 7 continued-fraction tests) depend only on `[propext, Classical.choice, Quot.sound]` (or a subset). | `kernel-checked` | `lean/AXIOMS_OUTPUT.txt`, `lake build` (fresh clone), CI | Lean v4.35.0; `leanchecker-paranoid --fresh Solution` exit 0 recorded for v0.1.0 only; `lake check --paranoid`/`comparator` not run on the authoring box (no bwrap). |
| C-03 | Every nontrivial positive cycle of the shortcut map has all elements `> 2^18`, at least 971 odd steps and period `≥ 1539`. | `kernel-checked` | `collatz_nontrivial_cycle_odd_steps_ge_971`, `…_971_cf` | Far weaker than the literature (Eliahou 1993, Hercher 2023). Cycles only. |
| C-04 | **If** every `1 ≤ n ≤ 2^71` reaches 1 (Barina 2025), every nontrivial positive cycle has `≥ 72 057 431 991` odd steps and period `≥ 114 208 327 604`. | `conditional` | `collatz_nontrivial_cycle_odd_steps_ge_of_barina` | The `2^71` verification is a published computation, NOT proved here. Equals the number the literature reports. |
| C-05 | Analogous conditional bounds for `B = 2^40` (`≥ 17 087 915` period, Eliahou's number) and `B = 2^60`. | `conditional` | `…_of_verified_2pow40/60` | Same caveat. |
| C-06 | No cycle with 1, 2, 3 or 4 odd steps other than `{1,2}`; none of period ≤ 7; no nonzero multiple of 3 on any cycle. | `kernel-checked` | `thm_collatz_positive_cycle_{one,two,three,four}_odd`, `thm_collatz_cycle_no_div3` | |
| C-07 | The bounds fail, as they must, for the trivial cycle, negative cycles (−1, −5, −17), `3n−1`, and `5x+1`. | `kernel-checked` | `lean/Adversarial.lean`, `NonVacuity.lean` (`witness_collatz_5x1_short_cycle`), `CollatzContFracTests` | |
| C-08 | `mathlib-and-native/` results hold under the labels in its README (K / N⚠ / C). | mixed | `mathlib-and-native/*/AXIOMS_OUTPUT.txt` | `native_decide` trusts the compiler. |
| C-09 | The anomaly dossier and compute report are observations, not proofs. | `computed` / `heuristic` / `speculative` | `docs/COLLATZ-WTF-*`, `docs/COLLATZ-COMPUTE-REPORT.md` | Individual entries carry their own evidence tags. |
| C-10 | Base-3 carry laws and conservation on cycles; Steiner 1-circuit lock; `3x±c` sign/mirror conjugacy incl. mod-`M` quotients; Syracuse conjugacy; `qx+1` and `3 ∣ c` obstructions; 2-circuit equation (ported from atlas v0.11.0/v0.12.0). | `kernel-checked` | `CollatzLean/Collatz.lean` §IX, `CollatzLean/CollatzFrontierChain.lean`, `lean/STATEMENT_FIDELITY.md` | Structural facts; none excludes a nontrivial cycle in general. |
| C-11 | Every positive Steiner 1-circuit other than `x = 1` has `o ≥ 890 638 885 193` (unconditional). | `kernel-checked` | `thm_collatz_unconditional_one_circuit_ge_890B` | Steiner (1977) proved no nontrivial 1-circuit exists; this is weaker. |
| C-12 | Native engines in `dossier/native/` agree bit-for-bit across C17, x86-64 asm, C++20, safe Rust and Python on their committed snapshots. | `computed` | `tests/test_collatz_instruments.py`, CI `native-catalytic-audit` | Finite computations; no proof content. |

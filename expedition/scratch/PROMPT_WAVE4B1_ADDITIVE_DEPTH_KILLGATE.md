You are resolving ONE sharp read-only mathematical kill-gate in `lsernau/abc-lean` (NO Lean edits, NO `lake`/`lean`).
STRICT TURN BUDGET: Spend AT MOST 10 tool calls reading files (`rg` + targeted slices of `repo/src/New/WittVanishing/Gluing/*.lean`, `repo/src/New/WittVanishing/Main.lean`, and `astra_unlocks/SOP27_WHY_PEEL_LPI144_ABC_UNLOCKS.md`), then IMMEDIATELY write BOTH output files BEFORE turn 16!

Kill-Gate — **Additive-Depth Chart-Composition (`WittVanishing/Gluing`)**:
1. Pinpoint the exact `file:line` and Lean theorem name where gluing/composing charts compounds Witt truncation depth multiplicatively (`m = 2^l`) rather than additively (`l₁ + l₂`).
2. Prove or refute: Can `WittVanishing/Gluing` replace multiplicative depth compounding with additive depth (`l₁ + l₂`), OR is there a sharp algebraic obstruction (e.g. Witt carry polynomial degree / Frobenius lift / `W_m(F_p)` cardinality)?
3. Give ONE concrete minimal algebraic witness (e.g. `W_2(F_p)` / `W_4(F_p)` carry polynomial or exact gluing exponent) proving your verdict (`OBSTRUCTION_PROVED` or `SWAP_VIABLE`) + exact remaining escape hatch (e.g. Buium `p`-jets + exponential slope decay).
4. Check if `Serre/Explicit.lean` (`2^2^109`) or `AbcNumberField` can also be sharpened by Astra's `j=2868` parameter tweak (1 short paragraph with exact `file:line`).

Write TWO files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/`:
1. `ADDITIVE_DEPTH_KILLGATE.md` (concise, rigorous, exact `file:line` + witness + verdict)
2. `ADDITIVE_DEPTH_SUMMARY.md` (STRICTLY `<=25` lines executive summary).

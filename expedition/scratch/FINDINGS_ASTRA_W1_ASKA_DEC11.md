# aska-physical · 2026-12-11 · OptiFab #11
SOP-9 counted 14 active repos (13 public), 49 non-main heads, 10 open PRs and 48 open issues. See ASKA_PHYSICAL_INVENTORY_DEC11.md.
OptiFab links the plant contract to workload control. Issue #11 lacked a dispatch solution and its original uniform energy slope makes placement degenerate.
Local only · aska-physical/optifab · feat/astra-w1-envelope · dbe7470f606e0a51e41cddfe0c4bee7fdc6f9a2f
Base 09180cb85e47f8c25ea79bcc125de28cd76c0b39. Merge-tree clean with #26, #29, #30, #31. #12 already conflicts with main in index.html.
## Result
Exact rational LP for N always-on sites, slot floors, nameplates, net cooling and finite no-recharge stores. Residual flow returns a primal/dual optimum or an explicit deficient cut, floor or store.
The 24-hour scenario uses 30/38 °C, quarter-MW operating floors rounded up under A-4, 8/9 MW net cooling and 2.5 MWh thermal storage each.
Assume electrical loop COP = 28 × 12/(T−18). For 247 MWh IT the optimum is 1810/7 MWh variable, 1210424/4375 MWh including fixed terms.
Hours 14–16 fit exactly 56 MWh with demands 18,19,19. At 19,19,19 the shortfall is 1 MWh. Adding 2⁻¹⁸⁰ MWh at the boundary fails by exactly that amount.
Law 4 · New here are the OptiFab reduction, replayable energy and cut witnesses, and proofs. Flow, LP duality and the upstream A-4 balance are established inputs.
MODEL / CHECKER only. Electrical sensitivity and capacities are hypothetical. Static margins only for PlantGate debit replay. No measured gain, controller, recharge model or human sign-off.
## Verification
New standalone Lean 4.36.0 Init project built. leanchecker --fresh -v Day RC=0 including Dispatch. All 18 authored theorem bodies have [] axioms and all 18 Prop binders occur.
Lean covers the residual pricing bound, exact band projection, rational refinements and both day examples. Python and physical assumptions remain outside the proof.
CPython 3.12.16 passed 44 existing + 13 new tests and verify.py in each of -I -B, -I -O -B, -I -B -W error. Zero bare asserts. Map regeneration clean.
Independent grid DP matched the day and 600 seeded problems. 321 temperature comparisons, 6/6 code mutants killed, 4/4 positive store debits replayed. New suite also passed 3× on 3.14.8.
Legacy Lean 4.35.0 comparator accepted 24 claims under six kernels. 430000/430000 oracle cases ×3 and 3072/3072 ledger decisions matched. 30/30 controls.
CPU medians in ms on this host, CPython 3.12.16, one day per sample · solve incl. check 15.973 (101), check 1.006 (101), grid DP 33.174 (11). No throughput claim.
## SHA-256
- `905f298209f4690b0ae6ee748ab7e2a500f571b7b29a387d01b0b8fd79b2d88c` ASKA_PHYSICAL_INVENTORY_DEC11.md
- `638a75dda457bd93b843e9d4c51b74650ee5d287246f8000a170b1ce39f858dc` optifab/dispatch.py
- `de2960b200c04311ffa29bacf9427326d4149bedaa71167e8bb518b092b7f6eb` studies/campus-dispatch/day.json
- `3b75da036f5fe71b4e91f2e8ea399d299b2b8b3fde84afd815ed17fddadb1c8d` studies/campus-dispatch/lean/Dispatch.lean
- `12bab437069eca7785fe636f1c345eb932931ae9dbfae2cb5b728f269333c25a` studies/campus-dispatch/lean/Day.lean
- `f8189f74e3a23b66ee20e175eaca8789fd095116539bc937a771e63fca3248a2` tests/dispatch_oracle.py
- `0a775660940ca1c056ee0b86e6e4db112502a8b48a9e9e42ffcee17ea0c7a508` tests/test_dispatch.py
- `38806065d31082cd912c7cbc1159d31b7f9cf41d1e04368357a89760f6bc07ff` git diff --binary --full-index --no-ext-diff HEAD^ HEAD

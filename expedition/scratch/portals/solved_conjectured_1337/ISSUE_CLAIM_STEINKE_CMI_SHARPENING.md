I am claiming work on sharpening the Steinke–Zakynthinou threshold-CMI constant in `results/steinke-zakynthinou-thresholds/` and `lean/Conjectures/SteinkeZakynthinou.lean` (currently `≤ 300` nats in `shiftedTreeLearner_cmi_le` and `properThresholdTheorem_source`, `≤ 600` bits).

Looking through `PROOF.md` and the current `integral_poolCharge_le ≤ 146` bound (`2·146 + log 12 ≈ 294 ≤ 300`), four exact tightenings collapse the constant substantially:
- Tight geometric Cauchy–Schwarz `(r+1)/(r-1)` on the level weights,
- Leaf cost `3` and node charge `4` (via `⌈2(n+1)/s⌉·s ≤ 4n`),
- Transport bound `exp(D_0) ≤ 32/17`.

Together these bring the improper CMI bound below `144579 / 139264 ≈ 1.0382` nats and the proper bound below `1952085 / 487424 ≈ 4.0049` nats (with the exact analytic template evaluating to roughly `3.586` nats, and an arithmetic template floor of `2 ln 2 + 2 ln(1 + √2) > 3` on that upper-bound expression).

We already have the arithmetic core, universal structural lemmas, and rational certificates formalized cleanly in Lean 4 without Mathlib (`Foundation-0/math0#292`). Next step is porting the sharpening directly into `lean/Conjectures/SteinkeZakynthinou.lean` (or adding a clean companion module if keeping the original `≤ 300` proof intact is preferred — happy to follow whichever layout fits the repo best) and linking the follow-up PR back here to close this issue.

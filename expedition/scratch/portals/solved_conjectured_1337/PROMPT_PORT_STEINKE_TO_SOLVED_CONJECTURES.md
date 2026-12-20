# Task: Port Steinke–Zakynthinou Threshold-CMI Sharpening (`300 → < 4.01` nats) into `1337isnot1337/solved-conjectures` (Closing Claim Issue `#2664`)

We opened Claim Issue `1337isnot1337/solved-conjectures#2664` claiming the sharpening of `lean/Conjectures/SteinkeZakynthinou.lean` (`shiftedTreeLearner_cmi_le` and `properThresholdTheorem_source`, currently `≤ 300` nats / `≤ 600` bits) using our verified `Foundation-0/math0#292` sharpenings (improper `< 144579/139264 ≈ 1.0382` nats, proper `< 1952085/487424 ≈ 4.0049` nats).

## Important Environment Rule
- **External contributor host:** Run `lake build` / `lake env lean` **locally** — ignore any mention of a remote homelab in `solved-conjectures/AGENTS.md` and do NOT attempt remote SSH.
- **Do NOT touch `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/repo`** directly — work inside an isolated staging clone `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_1337_steinke_cmi/repo` branched from latest `origin/main` (`3794f408cb58f35ddc2767a5c7a2f2fc6562272e`), reusing `.lake` via `--reflink=auto` copy from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/repo/lean/.lake` ONLY if present and compatible (NEVER modify the source `.lake`!).
- **Do NOT push or open a PR yet** — coordinator will run blinded cross-family verification + `upstream_pr_preflight.py` first!

## Reference Material to Inspect First
1. Read `lean/Conjectures/SteinkeZakynthinou.lean` and EVERY submodule under `lean/Conjectures/SteinkeZakynthinou/` plus `results/steinke-zakynthinou-thresholds/` in `solved-conjectures`.
2. Inspect our verified `Foundation-0/math0#292` commit (`gh pr view 292 --repo Foundation-0/math0` or `git fetch` branch `feat/threshold-cmi-private-tag-sharpening-and-kl-walls` from `Foundation-0/math0` into a read-only ref) and `scratch/portals/solved_conjectured_1337/RECEIPT_STEINKE_CMI_REPAIRED.md`.

## Goal (Prefer Direct End-to-End Tightening First!)
1. **Option 1 (Best — Direct Mathlib Proof Tightening):** Inspect how `integral_poolCharge_le ≤ 146` and `poolInformation T ≤ 2 * poolCharge T + (log 4 + log 3)` are proved in `lean/Conjectures/SteinkeZakynthinou*`.
   - If our 4 exact sharpenings (tight geometric Cauchy–Schwarz `(r+1)/(r-1)`, leaf cost `3`, node charge `4` via `⌈2(n+1)/s⌉·s ≤ 4n`, transport `exp(D_0) ≤ 32/17`) can **directly sharpen the actual Mathlib `shiftedTreeLearner_cmi_le` / `properThresholdTheorem_source`** from `≤ 300` down to `≤ 5` (or exact `≤ 1952085 / 487424`, `< 4.01` nats — and bits version from `≤ 600` down to `≤ 6` or `≤ 8`!), DO THAT directly (preserving the original theorem signatures or providing both the sharpened theorem and backwards-compatible `≤ 300` corollary via `linarith` so zero downstream callers break!).
2. **Option 2 (Fallback ONLY if Option 1 requires rewriting the entire probabilistic construction beyond 900s):** Add a cleanly integrated, zero-Mathlib or Lean-4.35-compatible companion sharpening module `lean/Conjectures/SteinkeZakynthinou/SharpenedConstant.lean` (plus a sharp bound lemma tightening whatever sub-lemmas of `SteinkeZakynthinou` CAN be sharpened directly, e.g. `integral_poolCharge_le` or `poolCharge` / `poolInformation` constants!) AND update `results/steinke-zakynthinou-thresholds/README.md` honestly distinguishing what is tightened end-to-end vs in the arithmetic core.

## Verification Gates (MUST ALL PASS)
- `lake build Conjectures.SteinkeZakynthinou` (RC=0, 0 warnings, 0 `sorry`, 0 `axiom`, 0 `native_decide`, 0 `set_option` relaxations).
- `#print axioms` on EVERY new/modified main theorem (ONLY subsets of `{propext, Classical.choice, Quot.sound}`).
- Run ALL repo CI scripts in `solved-conjectures` (`scripts/` checks, just like Fast JL's 7/7 CI scripts!).
- Zero internal IDs (`SOP-`/`LPI-`/`EXP-`/`KG-`/`CS-`/`AUDIT-`), zero `/home/<user>` paths, zero model names, zero `Co-Authored-By`, commit author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` on branch `feat/sharpen-steinke-zakynthinou-cmi-constant`.

## Receipt
Write a concise `<=25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/RECEIPT_1337_STEINKE_PORT.md` stating Option 1 (end-to-end tightened constant!) vs Option 2, branch, commit SHA, exact tightened theorem statement(s), `#print axioms`, CI script exit codes, and `RG_EXIT=1`.

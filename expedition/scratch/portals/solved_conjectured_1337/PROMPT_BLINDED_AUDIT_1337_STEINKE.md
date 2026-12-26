# Task: Blinded Cross-Family Adversarial Audit of Steinke–Zakynthinou End-to-End CMI Tightening (`bc3477c8`)

Perform a strict, read-only blinded audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_1337_steinke_cmi/repo` (branch `feat/sharpen-steinke-zakynthinou-cmi-constant`, commit `bc3477c85fe4dc856686d4db711022be8757de86` vs `3794f408cb58f35ddc2767a5c7a2f2fc6562272e`).

## Blinded Rules
- **STRICTLY READ-ONLY** inside `pr_1337_steinke_cmi/repo` (do NOT edit files, push, or touch GitHub).
- **External contributor host:** Run `lake` / `lean` locally; do NOT attempt any remote SSH mentioned in `AGENTS.md`.

## Adversarial Checks
1. **Diff & Mathematical Soundness:** Inspect `git diff --stat 3794f408..bc3477c8` and read EVERY modified/added Lean file in full. Verify:
   - The sharpened theorems (`integral_poolCharge_le_sharp`, `integral_poolCharge_le_certified`, `shiftedTreeLearner_cmi_le_template`, `shiftedTreeLearner_cmi_le_sharp`, `shiftedTreeLearner_cmi_bits_le_sharp`, `properThresholdTheorem_source_sharp`) hold for the **exact same** `shiftedTreeLearner hn` / `poolMeasure n D` / `empiricalLoss` / `sourceEmpiricalLoss` objects as upstream `3794f408`, with ZERO weakened hypotheses, ZERO modified definitions, and ZERO broken backwards compatibility (prior `≤ 146` / `≤ 300` / `≤ 600` endpoints still proved cleanly).
   - Check the arithmetic bounds directly (`log 2 + 1323/4096 < 144579/139264`, `3 log 2 + log 3 + 1323/2048 ≤ 383/100`, `(383/100)/log 2 ≤ 6`).
2. **Kernel & Axiom Replay:**
   - Confirm `git status --short` is clean.
   - Run `lake build Conjectures.SteinkeZakynthinou` (RC=0, 0 warnings, 0 `sorry`/`axiom`/`native_decide`/`set_option` relaxations in diff).
   - Run `lake env python3 ../scripts/replay_lean.py --root Conjectures.SteinkeZakynthinou` (RC=0!).
   - Run `#print axioms` on `integral_poolCharge_le_sharp`, `shiftedTreeLearner_cmi_le_sharp`, `shiftedTreeLearner_cmi_bits_le_sharp`, `properThresholdTheorem_source_sharp`, `shiftedTreeLearner_cmi_le`, and `properThresholdTheorem_source` — confirm ONLY subsets of `{propext, Classical.choice, Quot.sound}`.
3. **Repo CI & Hygiene:**
   - Run `check_readme_verification.py`, `check_github_math.py --changed-since origin/main`, and check diff for zero internal IDs (`SOP-`/`LPI-`/`EXP-`/`KG-`/`CS-`/`AUDIT-`), zero `/home/<user>` paths, zero `Co-Authored-By`, author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
   - Check any prose changes in `results/steinke-zakynthinou-thresholds/` for honest scope and clean mathematical writing.

## Output
Write a concise `<=20`-line blinded verdict to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/RECEIPT_BLINDED_AUDIT_1337_STEINKE.md` starting with **`VERDICT=PASS`** or **`VERDICT=FAIL`** and listing each verified check.

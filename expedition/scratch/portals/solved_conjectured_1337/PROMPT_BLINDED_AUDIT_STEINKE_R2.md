# Task: Blinded Round-2 Adversarial Verification of Repaired Threshold-CMI Study (`c108bcc7`)

Perform a fast, strict, independent Round-2 audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_steinke_cmi_sharp/repo` (`studies/threshold-cmi-private-tag-sharpening/`, commit `c108bcc7e6cb49995a7bc590a25e100442f82981`).

## Blinded Verification Rules
- Do NOT edit any file inside `pr_math0_steinke_cmi_sharp/repo`.
- Check every item directly on disk (do NOT trust claims without re-verifying):
  1. **Direction fix (Item 5):** Read `ThresholdCMI/ExpressionFloor.lean` and `README.md` to confirm `2ln2 + 2ln(1+√2) > 3` is framed strictly as a floor on the *upper-bound template expression*, NEVER as a lower bound on optimal proper CMI, and confirm `TightnessBarrier.lean` is deleted.
  2. **Universally quantified theorems (`ThresholdCMI/StructuralTheorems.lean`):** Read the full file and verify the 12 universal theorems (`node_charge`, `geom_cs_identity`, etc.) are non-vacuous (hypotheses satisfiable, exact math matching `PROOF.md`, zero `sorry`, zero `axiom`, zero `native_decide`, zero `set_option` relaxations).
  3. **Exact Python verifier (`scripts/verify_threshold_cmi.py`):** Confirm zero `float(` anywhere (including error messages), zero bare `assert`s, and run `3× R4` (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, `-I -B -W error`) confirming identical stdout SHA-256 and RC=0.
  4. **Lean build & kernel check:** Confirm `git status --short` is clean (`.lake/` not tracked), run `lake build --wfail` + `$HOME/.local/bin/leanchecker --fresh` (`RC=0`), and confirm `#print axioms` on key theorems shows only standard axioms.
  5. **Hygiene:** Confirm zero internal IDs, zero `/home/<user>` paths, zero `Co-Authored-By`, author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.

## Output
Write a crisp `<=20`-line blinded verdict to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/RECEIPT_BLINDED_AUDIT_STEINKE_R2.md` starting with **`VERDICT=PASS`** or **`VERDICT=FAIL`** and listing each check's exact verified output.

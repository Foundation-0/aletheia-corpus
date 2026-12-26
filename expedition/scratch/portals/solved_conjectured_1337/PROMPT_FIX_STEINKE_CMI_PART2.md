# Task: Finish & Certify Steinke–Zakynthinou CMI Audit Repairs (Part 2 Continuation)

A prior worker already authored the repairs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_steinke_cmi_sharp/repo` (`studies/threshold-cmi-private-tag-sharpening/`), including `ThresholdCMI/ExpressionFloor.lean`, `ThresholdCMI/StructuralTheorems.lean`, updated `README.md`, `ThresholdCMI.lean`, `ExactKLBudget.lean`, `PrivateTagSharpening.lean`, and `scripts/verify_threshold_cmi.py`, and hit its wall-clock deadline before completing final build/verification/commit.

## Original Audit Checklist to Confirm 100% Fixed
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/RECEIPT_BLINDED_AUDIT_STEINKE_CMI.md` first, then confirm every single finding is resolved in the working tree:
1. **Item 5 direction fix:** `ExpressionFloor.lean` (replacing `TightnessBarrier.lean`) clearly frames the `> 3` floor as a lower bound on the *upper-bound expression* $2\ln 2 + 2\ln(1+\sqrt{2}) > 3$ (NOT a lower bound on optimal CMI!). Same clean framing in `README.md` and `verify_threshold_cmi.py`.
2. **Universally quantified Lean 4.36.0 theorems (`StructuralTheorems.lean`):** Real universal theorems (not just `decide` grid checks) for node-charge $\lceil 2(n+1)/s\rceil s \le 4n$ ($\forall n, s$) and geometric Cauchy–Schwarz / telescoping identities, with zero `sorry`, zero `axiom`, zero `native_decide`, zero `set_option` relaxations.
3. **Zero `float()` anywhere in `scripts/verify_threshold_cmi.py`** (including error/failure formatting strings!) and zero bare `assert`s.
4. **Zero internal IDs or hygiene leaks** across the entire study directory (`rg -n "SOP-|LPI-|EXP-Q|KG-|CS-|AUDIT-|/home/" studies/threshold-cmi-private-tag-sharpening` must return exit code 1!).

## Steps to Finish
1. In `studies/threshold-cmi-private-tag-sharpening/`, run `lake build` and fix any remaining Lean compile errors/warnings cleanly.
2. Run `$HOME/.local/bin/leanchecker --fresh` (must exit 0!) and check `#print axioms` on the main theorems in `StructuralTheorems.lean`, `ExpressionFloor.lean`, `ExactKLBudget.lean`, `PrivateTagSharpening.lean`.
3. Run `3× R4` on `scripts/verify_threshold_cmi.py` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm all 3 exit 0 with identical stdout SHA-256.
4. Ensure `.lake/` is ignored (NOT staged in git!), stage all modified/added/deleted source files cleanly, and commit on branch `feat/threshold-cmi-private-tag-sharpening-and-kl-walls` with author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (ZERO `Co-Authored-By`). **Do NOT push or open a PR yet** — coordinator will run Round-2 blinded audit first!
5. Write a `<=25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/RECEIPT_STEINKE_CMI_REPAIRED.md` with exact commit SHA, theorem count (breaking out universally quantified vs finite certs), `#print axioms`, `leanchecker --fresh` RC, `3× R4` SHA-256, and hygiene grep `RG_EXIT=1`.

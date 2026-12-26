Run a strict, blinded **Palomar Editorial & Mechanical Pre-Flight Audit (`PE-01..04`)** of `/var/tmp/math0_bala_palomar/results/bala-supercongruence-classification/` (`Foundation-0/math0` branch `palomar/bala-supercongruence` commit `b7b7f1e22c3a6fcfd2c2f38ee538315221076732`) AND check its live GitHub Actions CI run `49534385079`!

TARGET RUNTIME: <= 2 MINUTES (be crisp and surgical — do NOT run `lake build`!).
1. Read ONLY:
   - `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/skills/aletheia-research/references/PALOMAR_EDITORIAL_CHECKLIST.md`
   - `/var/tmp/math0_bala_palomar/results/bala-supercongruence-classification/{Challenge.lean,Solution.lean,comparator.json,formalization.yaml,README.md}`
2. Run `gh run view 49534385079 --repo Foundation-0/math0 --json status,conclusion,url` (single command, no polling loop!).
3. Audit EVERY single `PE-01..04` editorial trap (like those that triggered warnings/blocks on Palomar #1 & #2):
   - **PE-01 (Scope & Quantifier Precision):** Does EVERY prose/YAML claim in `formalization.yaml` and `README.md` match the exact Lean signatures in `Challenge.lean` (`Base`, `integralBase`, `Tower`, `TowerQ`, `hs : 1 ≤ s`, prime `p ≥ 5`, `5 ∤ b`, `n, r ≥ 1`, modulus `p^(3*r)`) with ZERO overclaim or silent restriction?
   - **PE-02 (Definitions & Projections):** Are all named operations/definitions (`Base`, reduced numerator/denominator, `fiveAdicLocus` vs `fiveAdicLocusQ`) described accurately without conflating distinct maps?
   - **PE-03 (Boundary / Edge Cases):** Check `s = 1`, `s = 2`, `s = 3, 4`, `s ≥ 5`, `m = 0`, negative `m`, `c = 0`, `c = -4` — does any sentence overclaim or miss an edge case?
   - **PE-04 (Attribution & Transparent AI Disclosure):** Are Peter Bala's original conjectures/OEIS background cleanly distinguished from our universal classification & `p=5` `Q_5`-locus formalization? Is the human author (**Ahraz Arifuddin**) and AI system/model role disclosure present and factually transparent in `formalization.yaml` & `README.md`?
   - **Hygiene:** Confirm `0` host paths (`[REDACTED_SECRET:unix_home_path]`), `0` internal IDs (`EXP-*`, `Track S*`, `SOP-*`, `LPI-*`, `Wave 1/2/3`), `0` secrets, `"permitted_axioms": ["propext"]` consistent with `Challenge.lean`/`Solution.lean`.
4. Write the blinded audit report (`0` model/CLI names in the verdict/evaluator metadata, though reviewing the repo's own `formalization.yaml` AI-disclosure compliance is part of PE-04!) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_PALOMAR_SUB8_BALA.md`
5. If Verdict is `PASS` (0 blocking issues) AND CI run `49534385079` is `success`, update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/palomar-submissions/08_bala_supercongruence.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/palomar-submissions/INDEX.md` to `READY_TO_SUBMIT (CI GREEN + PE-01..04 PASS)` (with the CI run URL!). If there is ANY blocking issue, list it verbatim so we fix it immediately!
6. Write a compact (`<= 12` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/audit_palomar_sub8_receipt.txt`.

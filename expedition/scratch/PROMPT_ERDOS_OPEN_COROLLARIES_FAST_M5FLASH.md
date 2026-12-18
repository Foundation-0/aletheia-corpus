You are executing Wave 2C-Prep (FAST FOCUSED MODE) of LPI-144: Identify the Top 10 genuinely **OPEN** Erdős problems that are direct, 0-extra-hypothesis Lean 4 corollaries of `lsernau/abc-lean`'s pure-Mathlib theorems (`Theorems.abc`, `Theorems.abc_finite`, `Theorems.abc_explicit`, `Theorems.riemannHypothesis`, `Theorems.generalizedRiemannHypothesis`, `Theorems.erdos_szemeredi`, plus `Pillai`, `FermatCatalan`, `PolynomialValues`, `Skolem`, `Vojta`, `Mordell`, `Siegel`).

EFFICIENCY RULE (CRITICAL — finish in <180s!):
- Do NOT run slow one-by-one `gh api` loops over 100+ problems!
- First check what is ALREADY cached locally in:
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/_sources/`
  2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/alpoge_site/statements_extracted/` (to exclude anything already in the 41 statements!)
  3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/REPORT_FULL_EXCAVATION.md` (to see exact `src/Theorems/` signatures in `abc-lean` — do NOT run `lake` or touch `repo/.lake/`!)
  4. Our local Erdős database (`rg --files [REDACTED_SECRET:unix_home_path]/Projects/expedition | grep -i erdos` — filter with ONE Python script!).
- Pick the **Top 12 sharpest candidates** via Python over local files FIRST, THEN run at most 1–2 fast batched `gh` / `curl` checks against `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/<N>.lean`) and `erdosproblems.com` ONLY on those top 12!

STRICT MATHEMATICAL KILL-GATE (Laws 2, 3, 4):
For every candidate, check rigorously:
1. **Verified OPEN:** Not already solved/disproved on `erdosproblems.com`, NOT already in the 41 Alpöge / `abc-lean` theorems, and NO open PR in `google-deepmind/formal-conjectures` already closing it.
2. **Exact Zero-Extra-Hypothesis Reduction:** Does `Theorems.abc` / `abc_finite` / `riemannHypothesis` / `generalizedRiemannHypothesis` / `erdos_szemeredi` / `Pillai` / `PolynomialValues` / `Vojta` / `Mordell` / `Skolem` imply the **EXACT** statement of the Erdős problem with **ZERO unproved extra hypotheses**?
   - Explicitly check classic ABC/GRH/Vojta/Pillai Erdős targets:
     * **Erdős #364** (three consecutive powerful numbers — check exact wording: "none" vs "finitely many"! Note: qualitative ABC implies finitely many, NOT none unless explicit constant is small enough!)
     * **Erdős #367, #368, #374, #405, #415, #686, #935, #1103, #318, #360, #362, #365, #366, #369, #370, #371, #372, #373, #375, #382, #384, #388, #390, #392, #394, #400, #401, #402, #403, #404, #408, #409, #412, #413, #414, #429, #678, #679, #680, #681, #682, #683, #684, #685, #728, #729, #730, #849, #850, #851, #852, #931, #932, #934, #936, #937, #938, #940, #941, #942, #943, #945, #947, #949, #1055, #1056, #1057, #1058, #1060, #1061, #1062, #1063, #1065, #1066, #1067, #1068, #1070, #1071, #1072, #1073, #1075, #1076, #1077, #1078, #1080, #1081, #1082, #1085, #1090, #1092, #1095, #1100, #1101, #1102, #1104** — AND ANY OTHER open Erdős problem in our 608-problem local DB whose notes mention ABC, Vojta, GRH, RH, Pillai, Faltings, Mordell, Siegel, Granville, Silverman, Wieferich, powerful, squarefree, Brocard, Erdős–Moser, Erdős–Woods, sum-product, or Skolem!
   - Also check `Foundation-0/math0` open conjectures / `formal-conjectures` non-Erdős open problems (e.g. Silverman non-Wieferich primes, Granville squarefree values, Hall's conjecture, Brocard, Erdős–Woods finiteness)!
3. **Short, Clean Lean 4 Formalization Path:** Estimate Lean proof length (`<=250` lines) from the exact Mathlib statement of `Theorems.abc` / `riemannHypothesis` / `generalizedRiemannHypothesis` / `erdos_szemeredi` / `PolynomialValues` / `Pillai`! Record exact `FormalConjectures/ErdosProblems/<N>.lean` theorem signature if it exists!

Deliverables (WRITE BOTH BEFORE FINISHING!):
1. Full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/ERDOS_COROLLARY_TARGETS.md`
2. Compact executive summary (`<=36` lines!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/ERDOS_TARGETS_SUMMARY.md` ranking Top 10 sharpest **100% OPEN, zero-extra-hypothesis** Lean-4 formalizable targets with: Problem #, exact dependency (`Theorems.abc`, `GRH`, etc.), `formal-conjectures` path, proof sketch, and kill-gate verdict.

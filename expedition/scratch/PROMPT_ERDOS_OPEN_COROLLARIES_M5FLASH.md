You are executing Wave 2C-Prep of LPI-144: Harvesting **OPEN** Erdős problems (on erdosproblems.com + `google-deepmind/formal-conjectures`) that are direct, provable Lean 4 corollaries of the flagship theorems in `lsernau/abc-lean` / Alpöge et al. (`Abc` with explicit constant, `AbcNumberField`, `Szpiro`, `Vojta`, `Mordell`, `Faltings`, `Siegel`, `Pillai`, `FermatCatalan`, `PolynomialValues`, `FourTermEquation`, `ErdosSzemeredi`, `Skolem`, `ERH`/`Riemann`, `ArtinHolomorphy`, `ZilberPink`, `BombieriLang`).

DO NOT touch `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/` (another worker is auditing it right now).

Your inputs:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/alpoge_site/statements_extracted/` (the 41 statements — check these so we NEVER claim something already proved inside the 41!).
2. Our local Erdős & `math0` data in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (search for `erdos_portal`, `erdos`, `ERDOS` trackers to see our 608 open Erdős problems & active exclusion list).
3. Read-only `gh` / public API checks against `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/*.lean`) to pull exact Lean 4 formal statements & check open PRs/status so we have zero collisions and verified OPEN status!

Tasks (strict Laws 2, 3, 4, 5):
1. **Cross-check Candidate Open Erdős Problems** against:
   - Classic & subtle consequences of **ABC (both standard qualitative `∀ ε > 0, ∃ C` AND explicit ABC `c ≤ C(ε) rad(abc)^{1+ε}`)**, **Vojta**, **Pillai**, **Fermat–Catalan**, **PolynomialValues (Granville squarefree values)**, **Erdős–Szemerédi**, **Mordell/Siegel**, **Skolem**, **ERH/GRH**:
     Examples to verify status & exact reducibility (AND hunt for MORE in our 608 open Erdős list!):
     * Erdős #364 (no three consecutive powerful numbers — qualitative ABC gives finiteness; wait: check exact statement of #364: finiteness vs none at all! If "finitely many", ABC closes it directly! If "none at all", check whether explicit ABC constant is too huge or if another Erdős problem asks for finiteness!)
     * Erdős #367, #368, #374, #405, #415, #686, #935, #1103, #318, #360, #361, #362, #363, #365, #366, #369, #370, #371, #372, #373, #375, #376, #382, #384, #388, #390, #391, #392, #393, #394, #395, #400, #401, #402, #403, #404, #406, #408, #409, #410, #412, #413, #414, #429, #431, #678, #679, #680, #681, #682, #683, #684, #685, #728, #729, #730, #849, #850, #851, #852, #912, #913, #914, #915, #916, #917, #918, #919, #920, #921, #922, #923, #924, #925, #926, #927, #928, #929, #930, #931, #932, #933, #934, #936, #937, #938, #939, #940, #941, #942, #943, #944, #945, #946, #947, #948, #949, #950, #1055, #1056, #1057, #1058, #1059, #1060, #1061, #1062, #1063, #1064, #1065, #1066, #1067, #1068, #1069, #1070, #1071, #1072, #1073, #1074, #1075, #1076, #1077, #1078, #1079, #1080, #1081, #1082, #1083, #1084, #1085, #1086, #1087, #1088, #1089, #1090, #1091, #1092, #1093, #1094, #1095, #1096, #1097, #1098, #1099, #1100, #1101, #1102, #1104...
     * Specifically search our local 608-problem Erdős database for keywords: `powerful`, `squarefree`, `rad`, `ABC`, `Vojta`, `GRH`, `RH`, `Riemann`, `Faltings`, `Mordell`, `Siegel`, `Pillai`, `Catalan`, `Wieferich`, `Brocard`, `Moser`, `Woods`, `smooth`, `P(n)`, `prime factor`, `consecutive`, `factorial`, `polynomial`, `sum-product`, `Erdős–Szemerédi`, `Skolem`, `recurence`, `recurrence`, `elliptic`, `torsion`, `Fermat`, `Diophantine`, `finitely many`, `infinitely many`!
2. **Strict Adversarial Kill-Gate for EVERY Candidate:**
   For each shortlisted candidate (aim for top 10–15 genuinely OPEN problems!):
   - Verify it is **CURRENTLY OPEN** (not solved, not disproved, not already in the 41 Alpöge statements, no open PR in `google-deepmind/formal-conjectures` already solving it).
   - Check the **EXACT statement** (does `abc` / `GRH` / `Vojta` / `Pillai` / `PolynomialValues` / `ErdosSzemeredi` / `Skolem` imply the **EXACT** open problem **WITHOUT ANY EXTRA UNPROVED HYPOTHESIS**? Reject any candidate that needs e.g. uniform ABC or Bunyakovsky or Schinzel or Cramér unless that theorem is actually in the 41!).
   - Check whether the reduction proof from `Abc` / `ERH` / `Vojta` / `PolynomialValues` / `Pillai` / `FermatCatalan` / `Mordell` / `Siegel` / `Skolem` / `ErdosSzemeredi` is **elementary / short enough (10–250 lines of Lean 4)** to formalize completely with `0 sorry` by Mistral-5 Flash or GPT-6.3-Astra!
   - Record whether the `google-deepmind/formal-conjectures` repo ALREADY has a `.lean` statement file for it (and cite exact file path + theorem signature!).
3. **Also Check `Foundation-0/math0` & `incentre-lattices` Direct Corollaries:**
   - Are there any open conjectures in our own `Foundation-0/math0` (or `incentre-lattices` / `bayt-al-hikma`) that become immediate corollaries of ABC / Vojta / ERH / Pillai / `WittVanishing`?

Deliverables:
- Full ranked catalogue: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/ERDOS_COROLLARY_TARGETS.md`
- Compact executive summary (`<=36` lines!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/ERDOS_TARGETS_SUMMARY.md` listing the Top 10 sharpest **100% OPEN, zero-extra-hypothesis, short-Lean-proof** Erdős targets with exact theorem dependency (`Abc`, `ERH`, `Vojta`, `PolynomialValues`, `Pillai`, etc.), `formal-conjectures` file path (if any), proof sketch length, and kill-gate check.

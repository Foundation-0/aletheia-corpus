from pathlib import Path

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/math0/studies/roth_vojta_converse_motives")


def replace_exact(name, old, new, count=1):
    path = ROOT / name
    text = path.read_text(encoding="utf-8")
    actual = text.count(old)
    if actual != count:
        raise SystemExit(f"{name}: expected {count} occurrences, found {actual}: {old!r}")
    path.write_text(text.replace(old, new), encoding="utf-8")


lean = "RothVojtaConverseMotivesEngine.lean"
replace_exact(lean, "## Wave 3D Capstone (`RothVojtaConverseMotivesEngine.lean`)", "## Standalone Study (`RothVojtaConverseMotivesEngine.lean`)")
replace_exact(lean, "  (`[REDACTED_SECRET:private_org_ref]#76`) and `defectBudget` / `trap` / `coerciveTrap`\n  (`Foundation-0/math0#624`), plus four axiom-free certified rational curve approximation witnesses.", "  and `defectBudget` / `trap` / `coerciveTrap`, plus four axiom-free certified rational\n  curve approximation witnesses.")
replace_exact(lean, "  Analytic-Continuation-Over-The-Line Coercivity Obstruction (bridging `math0#623` T4 untwisted\n  positivity failure and the explicit off-line zero quartet `s_0 = 3/4 + i` in `Re(s) > 1/2`).", "  Analytic-Continuation-Over-The-Line Coercivity Obstruction, including the untwisted\n  positivity failure and the explicit off-line zero quartet `s_0 = 3/4 + i` in `Re(s) > 1/2`.")
replace_exact(lean, "    (`[REDACTED_SECRET:private_org_ref]#76` x `Foundation-0/math0#624`) (`DilationDefectBridge`)", "    (`DilationDefectBridge`)")
replace_exact(lean, "/-- Shared `P1 + P2 + P4` quantitative coercivity triple from `[REDACTED_SECRET:private_org_ref]#76`. -/", "/-- Shared `P1 + P2 + P4` quantitative coercivity triple for the residual height budget. -/")
replace_exact(lean, "/-- **Exact Vojta / Stepanov Dilation-Defect Decomposition (`definition#76` x `math0#624`):**", "/-- **Exact Vojta / Stepanov Dilation-Defect Decomposition:**")
replace_exact(lean, "/-- **Obstruction Half A (`math0#623` T4 Bridge — Untwisted Two-Sided Positivity vs Odd Root Number):**", "/-- **Obstruction Half A (Untwisted Two-Sided Positivity vs Odd Root Number):**")
replace_exact(lean, "Self-contained normalized `List Rat`", "Self-contained normalised `List Rat`")
replace_exact(lean, "Wronskian factorization", "Wronskian factorisation")
replace_exact(lean, "Master Stepanov-Wronskian Factorization Identity", "Master Stepanov-Wronskian Factorisation Identity")

primary = "verify_roth_vojta_converse.py"
replace_exact(primary, '"""Primary R4 exact-rational verifier for Wave 3D (`RothVojtaConverseMotivesEngine.lean`).', '"""Primary R4 exact-rational verifier for `RothVojtaConverseMotivesEngine.lean`.')

oracle = "independent_oracle_roth_vojta.py"
replace_exact(oracle, '"""Independent zero-shared-code R4 oracle for Wave 3D (`RothVojtaConverseMotivesEngine.lean`).', '"""Independent zero-shared-code R4 oracle for `RothVojtaConverseMotivesEngine.lean`.')

monograph = "ROTH_VOJTA_CONVERSE_MOTIVES_MONOGRAPH.md"
replace_exact(monograph, "Mapping the Stepanov–Osgood budget into the `P1 + P2 + P4` coercivity structure (`P124Triple`, matching [DilationDefectCoercivityUnification.lean](../buckmaster_nye_strike5_carbon_unification/DilationDefectCoercivityUnification.lean) and `coerciveTrap` in [StepanovOverWeilEngine.lean](../wave3_stepanov_over_weil_astra/StepanovOverWeilEngine.lean)) identifies the residual degree slack:", "Mapping the Stepanov–Osgood budget into the `P1 + P2 + P4` coercivity structure (`P124Triple` and `coerciveTrap`) identifies the residual degree slack:")
replace_exact(monograph, "The curve $E_5 : y^2 = x^3 - 25x$ (conductor $N = 800$, bridging [HerbertBSDBenchmarkE5.lean](../herbert_bsd_zenodo_25838980/HerbertBSDBenchmarkE5.lean)) has complex multiplication", "The curve $E_5 : y^2 = x^3 - 25x$ (conductor $N = 800$) has complex multiplication")
replace_exact(monograph, "requires global Frobenius/Stepanov spectral positivity (`StepanovOverWeilEngine.lean`).", "requires global Frobenius and Stepanov spectral positivity.")
replace_exact(monograph, "requires self-adjoint Frobenius eigenvalues (`StepanovOverWeilEngine.lean`) or Euler-product Rankin–Selberg positivity.", "requires self-adjoint Frobenius eigenvalues or Euler-product Rankin–Selberg positivity.")
replace_exact(monograph, "## 4. Recursive Four-Tier Causal Peel (T1 to T4)", "## 4. Four-Level Causal Analysis")
for level in range(1, 5):
    replace_exact(monograph, f"**T{level} ", f"**Level {level} ", count=2)
replace_exact(monograph, "## 5. Novelty Taxonomy and Scope Boundary (Zero Overclaims)\n\n| Tag | Classification | Scope in This Package |\n| :---: | :--- | :--- |\n| `N0` | Classical foundations formalised from scratch over `Std` |", "## 5. Scope Boundary and Claim Classification\n\n| Classification | Scope in This Package |\n| :--- | :--- |\n| Classical foundations formalised from scratch over `Std` |")
replace_exact(monograph, "| `N1` | New formal cross-spine synthesis and explicit falsifier theorems |", "| New formal connections and explicit falsifier theorems |")
replace_exact(monograph, "| `N2` | Unconditional open conjectures | **None claimed.**", "| Unconditional open conjectures | **None claimed.**")
replace_exact(monograph, "Kummer Factorization", "Kummer Factorisation")
replace_exact(monograph, "Exact Kummer factorization", "Exact Kummer factorisation")
replace_exact(monograph, "centered variable", "centred variable")
replace_exact(monograph, "Generalized Riemann Hypothesis", "Generalised Riemann Hypothesis")

for name in (lean, primary, oracle, monograph):
    path = ROOT / name
    text = path.read_text(encoding="utf-8")
    text = text.replace("—", "-").replace("–", "-")
    text = text.replace("‘", "'").replace("’", "'")
    text = text.replace("“", '"').replace("”", '"')
    path.write_text(text, encoding="utf-8")

# Stage-1 Verification Report: `EXP-PLATONIC-WSP-INTERP-V1`

- **Date (UTC):** `2026-12-06`
- **Verification Mode:** `live_lean` (`in_script_live_lean_plus_external_cli_audit_check`)
- **Overall Integrity Pass:** `True` (`7/7` kill gates)
- **Verdict Payload SHA-256:** `70bc94a20cf85d49ce5a8c60ddb7a0f7f30fae4ec8f15db239c352e5f59b242d`

## Honest Pre-Registered Hypothesis Verdicts (Law 4 & Law 5)

- **`H-PK-INTERP-1` (Synthetic SGD vs WSP_exact vs M2S_deltaW Core vs Nuisance):** **`FALSIFIED`**
  - `SGD_A <-> WSP_exact` Core `R^2 = 1.000000` | Nuisance `R^2 = 0.713525` | Clean shuffled null max `R^2 = -0.030022`
- **`H-PK-INTERP-2` (Cross-Family `Gemma-4-E2B-it <-> Qwen3.5-9B` Verifier-Cov Causal Key Shift & Concentration):** **`PARTIAL/FRAGILE`**
  - Base `R^2 = 0.832391` | Post-`M2S` `R^2 = 0.844596` | Post-`M_shuf` `R^2 = 0.828391`
  - Causal shift margin (`M2S - M_shuf`): `Delta R^2 = +0.016205`, `Delta cos_centered = +0.009261`
  - Shared top-16 Plato's Key subspace enrichment vs exact `16/d` null: Gemma-4 `12.34x`, Qwen3.5 `11.40x`
- **`H-PK-INTERP-3` (Forced Core vs Top-3 Outlier-Sink Gauge Decomposition via `Had163` & `G_dual`):** **`PARTIAL/FRAGILE`** (Diagnosis: `MIXED_PARTIAL_OVERLAP`)
  - `O0_raw R^2 = 0.832391` vs clean `O0_shuf R^2 = -0.040863`
  - `O1_top3_removed R^2 = 0.832066` | `O1_top3_only R^2 = 0.668467`
  - `Had163` FP32 `|Delta R^2| = 0.00e+00` | Kurtosis drop: Gemma-4 `93.98%`, Qwen3.5 `93.42%`
  - 3-bit centered cosine: `O2_rtn_3bit = 0.885644`, `O2_had163_3bit = 0.888300`, `O3_gdual_3bit = 0.889732`

## Formal Verification, Compute Guardrails & Kill Gates

- **Pure-`Init` Lean `4.36.0` (`PlatonicGaugeBridge.lean`):** LIVE VERIFIED (`lake build` 0w, `VerifyAxioms.lean` 229/229 literal `[]`, `leanchecker --fresh` RC=0/0)
- **Exact-`Q` Oracle AST Audit:** `PASS` (`5960` AST nodes walked, `0` float, `0` bare assert)
- **Sequential 2026 Frontier Telemetry (`$0.00`, Offline CPU, `host_resource_guard.py`):**
  - Family A `google/gemma-4-E2B-it`: Peak RSS `2352.0 MiB`, wall `285.7s`
  - Family B `Qwen/Qwen3.5-9B`: Peak RSS `2606.5 MiB`, wall `509.6s`
- **R5 Negative Controls:** `18/18` declared & verified in `test_platonic_interp.py`
- **Kill Gates:** `KG-1=PASS`, `KG-2=PASS`, `KG-3=PASS`, `KG-4=PASS`, `KG-5=PASS`, `KG-6=PASS`, `KG-7=PASS`

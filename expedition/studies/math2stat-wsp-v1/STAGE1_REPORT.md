# `EXP-MATH2STAT-WSP-V1` Stage-1 Verification Report

- **Study ID:** `EXP-MATH2STAT-WSP-V1`
- **Verdict Payload SHA-256:** `40ec291aa2743bb74b8f02d86a62b79f5301add24fe10eeaaaf47dd2a78d7edd`
- **Axiom Verification Mode:** `live_lean_and_leanchecker_fresh`
- **Gate Verification Scope:** `in_script_live_lean_and_empirical`
- **Overall Integrity Gate (`KG-1` & `KG-6`):** `PASS`
- **Immutable Prereg Locks:** `PREREG_MATH2STAT_WSP_V1.md` (`bb6658db74dbe53c`) / `prereg_math2stat_wsp_v1.json` (`0f543531c603df5d`)

## Honest Hypothesis Verdicts (Zero Smuggling, Zero `test_eval` Peeking)

- **`H-M2S-1` (Gauge-Aligned Nullspace Compilation + Spectral Overlap Obstruction):** **`CONFIRMED`** (`KG-2=PASS`)
- **`H-M2S-2` (One-Shot Closed-Form Verifier-Covariance $\Delta W^*$):** **`PARTIAL_MARGIN_ONLY`**
  - Tier 1 Synthetic: **`PARTIAL_BORDERLINE_PASS_GAIN`** (`KG-3=PARTIAL/FAIL`, pass gain `+0.1469`, margin gain `+1.3005`, benign PPL ratio `1.0008x`)
  - Tier 2 Live Offline `Qwen/Qwen2.5-0.5B`: **`PARTIAL_MARGIN_ONLY`** (`KG-4=PARTIAL/FAIL`, `M0=0.2583`, `M5=0.2083`, `M6_shuf=0.1700`, `M7_benign_only=0.2167`, pass gain `-0.0500`, margin gain `+0.2098`, benign PPL ratio `1.0015x`, peak RSS `2439.4 MiB`)
- **`H-M2S-3` (Statistical-Rank Obstruction Law `N_cal < r`):** **`CONFIRMED_EXACT_RANK_LAW_FIXED_ALPHA_OVERBIASED_AT_LOW_NOISE`** (`KG-5=PARTIAL/FAIL`, core exact rank law=`True`)

## Formal Proof & Integrity Summary

- **Pure-`Init` Lean `4.36.0` (`MathToStatCompiler.lean`, `292` public theorems, `packages = []`):** LIVE VERIFIED (`lake build` RC=0, 0 warnings, `VerifyAxioms.lean` `292/292` literal `[]` axioms, `leanchecker --fresh` RC=0 on both modules)
- **Exact-$\mathbb{Q}$ Oracle (`math2stat_oracle.py`):** `payload_sha256=0fa9145c705daaf0`, AST nodes audited=`6538`, `pure_q_ast_pass=True`
- **Workspace Hygiene:** `source_and_artifact_files_scanned=13`, `PYCACHE=0`, `DOT_LAKE=0`, `ELF=0`, `SYMLINK=0`, `HOST_PATH_LEAKS=0`, `BARE_ASSERTS=0`
- **Disjoint Split Audit (Live `Qwen2.5-0.5B`):** `total_unique=360` (`cal_fit=160`, `cal_val=80`, `test_eval=120`, `0` cross-split leaks)

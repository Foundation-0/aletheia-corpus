# Moissanite Labs Public Promotion Receipt — Arm 3D (`Moissanite-Labs/transverse-interp / whitened-platos-key`)

- **Author Role:** `@ship-ti-arm3d` (`profiles/shipper.md`, strictly CPU-only, `0` GPU/weights)
- **Timestamp (UTC):** `2026-12-03T02:19:05Z`
- **Source Audit Receipt:** `verification/reports/AUDIT_S261_Q129_ARM3D_R2.md` (`opencode / opencode-go/glm-5.3` R2 **`PASS`**, `0 P0 | 0 P1 | 2 non-blocking P2`, all `10/10` R1 closed, `30/30` R5 PASS, `3x -I` bit-identical, `0d192d9f37393a5fa7de5662e0fb09655213ab8be3c7da91e6b0cc6bf6abb63a`)
- **Public Repository URL:** https://github.com/Moissanite-Labs/transverse-interp (`isPrivate == false`, License: `MIT`, `code-scanning/default-setup == "not-configured"`, custom `.github/workflows/codeql.yml` active)
- **Default Branch & Head Commit SHA:** `main` @ `492516ef5d74c4089f454e160aa42df225517e71` (fast-forwarded from `3a6b587a41a514b4b96f1b15d7ff626fe0ab8fb2` onto `492516ef5d74c4089f454e160aa42df225517e71`, `17` files changed, **8/8 core repository arms live**)
- **Breakthrough Tracker Update (`SOP-15`):** https://github.com/Moissanite-Labs/transverse-interp/issues/1#issuecomment-7365328703 (Issue `#2` strictly untouched per PI directive)
- **Local Clone Path:** `$HOME/Projects/transverse-interp` (`## main...origin/main`, `0` untracked files, `0` `__pycache__`/`.lake`/weights)
- **Sealed Source Immutability (`0` Edits Verified Pre- & Post-Ship):**
  - `track-s261-transverse-interpretability/arm3d_whitened_platos_key/` `tree_sha256 = e1f714a500efe77397a3ddf737a816b679aa08fb087b0c45585107f176e49906` (**MATCH** pre- and post-ship)

---

## 1. Public Pre-Flight & CodeQL Default-Setup Guard (`SOP-14`)

| Repository | `isPrivate` | License | `code-scanning/default-setup` | Action Taken |
| :--- | :---: | :---: | :---: | :--- |
| `Moissanite-Labs/transverse-interp` | `false` | `MIT` | `not-configured` | Preserved custom `.github/workflows/codeql.yml` (`python` + `actions`, zero SARIF conflict) |

---

## 2. Packaged Arm 3D Summary (`whitened-platos-key/`, Honest Negative Results Preserved)

- **Clean Public Export (`12` files, `0` internal IDs/host paths/weights):**
  - Scrubbed internal tracking IDs (`Track S*`, `EXP-Q*`, `Q129*`, `KG_*`, `SOP-*`, `CS-*`, `K-0*`, `AUDIT-*`, `PREREG_Q*`, `PRIOR_ART_*`, `#4xxx/#5xxx`, `expedition/track-`, `host_resource_guard`, `/home/*`) while preserving `100%` of measured empirical arrays, metrics (`model_spectrum_summary`, `g1_whitened_procrustes_by_pair`, `g2_causal_graft_and_mknn_diag`, `g3_alignment_predictors`, `stage_telemetry`), NVML telemetry, and deterministic verdict/report parity.
  - Updated root `README.md` to reflect all **8/8 core verified arms** (`906` Pure-`Init` Lean `4.36.0` declarations + `5` empirical/GPU arms), replacing the active Arm 3D roadmap placeholder with sealed results (`W_white` closes `90.2%` mean / `92.7%` unit NMSE gap, `6/6` live Full-Prefix KL reductions `+17.8%..+78.8%` `Holm p = 0.0030` [`G2_CAUSAL_GRAFT_AND_MKNN` PASS], raw `mKNN` fails `6/6`, `W_white` fails `layer_perm_white_null` on `4/6` pairs + `Inkling<->Gemma4` `< 80%` [`G1_WHITENED_PROCRUSTES` FAIL], `cka_readout_pullback` `+0.381/+0.409` misses `G3` [`G3_READOUT_ALIGNMENT_PREDICTOR` FAIL], `overall_pass = false`, `FAIL_INTEGRITY_OR_NULL_COLLAPSE`).
- **Updated Repo Harness & CI:** Added `whitened-platos-key/` required files to `tests/test_repo_hygiene.py`, added `whitened-platos-key/verify_whitened_platos_key.py --check --test` to `tests/run_checks.py` (`make verify-arms`), updated `Makefile` `clean` and `.github/workflows/ci.yml`.

---

## 3. Local & Live GitHub Actions Verification Matrix

- **Local `aletheia audit-check` (`$HOME/Projects/transverse-interp --safety-scan --include-host-hygiene`):** **`PASS`** (`96` files scanned, `10` `.py`, `37` `.json`; `0` CRLF, `0` `__pycache__`, `0` host/secret leaks, `0` syntax errors, `0` bare asserts, `0` unseeded RNG warnings, `0` JSON errors, `0` safety findings).
- **Local `make test-hygiene` (`3x -I` parity):** **`PASS`** (`96` files, `37` JSON, `19` Lean, `10` `.py`, `0` failures).
- **Local `make test-theory` (`3x -I` parity):** **`PASS`** (`23` tamper + `6` R5 scientific controls).
- **Local `whitened-platos-key/verify_whitened_platos_key.py --check --test` (empty-`HOME`, zero-HF-cache, `3x -I` parity):** **`PASS`** (`5888 B` bit-identical, `sha256:6c7add991575f5af3834d303ba46712a8b2f95624c782ce9a648d3524590f965`, `30/30` R5 PASS, `G2_CAUSAL_GRAFT_AND_MKNN = PASS`, `G4_RUNTIME_NVML_HYGIENE = PASS`, `overall_pass = false`, `FAIL_INTEGRITY_OR_NULL_COLLAPSE`).
- **Local `make verify-arms` (`3x -I` bit-identical across all `5` empirical arms):** **`PASS`** (`superposition-grokking` `2204 B`, `real-llm-tomography` `4567 B`, `platos-key-base-instruct` `3989 B`, `cross-family-stitching` `6010 B`, `whitened-platos-key` `5888 B`).
- **Live GitHub Actions CI (`main @ 492516ef5d74c4089f454e160aa42df225517e71`): `7 / 7` jobs GREEN**
  - **Transverse Interp Verification CI** (https://github.com/Moissanite-Labs/transverse-interp/actions/runs/47017872186): **`success`** (`5/5` jobs: `hygiene-and-theory-python` 3.11 / 3.12 / 3.13, `lean436-formal-kernel`, `empirical-arms-cpu-verify` all `success`).
  - **CodeQL** (https://github.com/Moissanite-Labs/transverse-interp/actions/runs/47017872280): **`success`** (`2/2` jobs: `Analyze (python)`, `Analyze (actions)` both `success`).

---

## 4. `SHA256SUMS` (`main @ 492516ef5d74c4089f454e160aa42df225517e71`, Verdict Payload `sha256:c3f9b63dd1aee48037cae1ae1c06031e4e580a55aba5a5c128c034118e71aebd`)

```text
bd2320ee448bfffa25b70267193f33cf29bff17035cad7cbb3078635999f5f0f  README.md
5812a1a1cecd017dd87d08f68a553f543feb79bb6b34bcc40f9b78f8cc8d7cd7  Makefile
9191f62c715cfcc1e72ad8d70243f9760479d3905949377ec21f7bbe1882ed77  .github/workflows/ci.yml
6109d6f240b2d6fd3739959efe5bf38f2490b362603e21399bfcaff9baeedd92  tests/run_checks.py
99a681fb5940f56ecc50568343ba7884f6c8642bc595a02ef6853357ba5e686c  tests/test_repo_hygiene.py
80390e89048bd15e8d4a524e147c96459c9211e826ce1cbe8dea174291415f8e  whitened-platos-key/PROTOCOL.md
6d909aaa3e6c4c2689599b1fca601f33280641f7b40fb8c12e0a6eab10f5f733  whitened-platos-key/REPORT.md
603a1e1d7b56485e8a7fd2948d74173e23a510551a6a19bb33ede84b04ac192d3  whitened-platos-key/metrics_extract_gemma4.json
532e611bb38a9d80a7fd2948d74173e23a510551a6a19bb33ede84b04ac192d3  whitened-platos-key/metrics_extract_inkling.json
43ffda7988084803432160d56024fe2bfb566c88f5707372a690913d3c9ec0e6  whitened-platos-key/metrics_extract_qwen_base.json
7543a4f22e89159726e8675a8365843a7f97c1034ea31bbe549d5f0cf88b1983  whitened-platos-key/metrics_fit_bridges_cpu.json
9a56bc96e600082feec4c837b8ac7c6206bd474d4d63a9e29e290842134ed34b  whitened-platos-key/metrics_graft_into_gemma4.json
3d4e430873cbed88535cb40d7c41969874f2d5e2baa84a78b0f06c2bf315fad7  whitened-platos-key/metrics_graft_into_inkling_from_gemma4.json
144d176978643657658ddb6d7b420a7aa9937835d6ccc2c5e871bf4e2d2180e8  whitened-platos-key/metrics_graft_into_inkling_from_qwen.json
b5d047c4eb719705f7f8d1995cc2145f2046713b72d9b52984e9f70733e902b9  whitened-platos-key/metrics_graft_into_qwen.json
7481ebfd1a29e1bac7c326b69b1c252115a7eec16e294f1f9247379c23d05add  whitened-platos-key/verdict.json
81f61da8d86d03e8e513c5ec8714e7a7e056e0d3dd8f11db58df7086096eb8f3  whitened-platos-key/verify_whitened_platos_key.py
```

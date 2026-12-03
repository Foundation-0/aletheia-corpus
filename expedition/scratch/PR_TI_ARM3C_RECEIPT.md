# Moissanite Labs Public Promotion Receipt — Arm 3C (`Moissanite-Labs/transverse-interp / cross-family-stitching`)

- **Author Role:** `@ship-ti-arm3c` (`profiles/shipper.md`, strictly CPU-only, `0` GPU/weights)
- **Timestamp (UTC):** `2026-12-03T01:14:00Z`
- **Source Audit Receipt:** `verification/reports/AUDIT_S261_Q129_ARM3C_R2.md` (`qwen / qwen4-max` R2 **`PASS`**, `0 P0 | 0 P1 | 2 cosmetic P2`, `0/0/0/0` C2 cross-split overlaps across `480/96/128` prompts & `4,440/928/1,120` tokens, `31/31` R5 PASS, `3x -I` bit-identical)
- **Public Repository URL:** https://github.com/Moissanite-Labs/transverse-interp (`isPrivate == false`, License: `MIT`, `code-scanning/default-setup == "not-configured"`, custom `.github/workflows/codeql.yml` active)
- **Default Branch & Head Commit SHA:** `main` @ `3a6b587a41a514b4b96f1b15d7ff626fe0ab8fb2` (fast-forwarded from `5f4b188` onto `3a6b587a41a514b4b96f1b15d7ff626fe0ab8fb2`, `15` files changed)
- **Breakthrough Tracker Update (`SOP-15`):** https://github.com/Moissanite-Labs/transverse-interp/issues/1#issuecomment-7364102826
- **Local Clone Path:** `$HOME/Projects/transverse-interp` (`## main...origin/main`, `0` untracked files, `0` `__pycache__`/`.lake`/weights)
- **Sealed Source Immutability (`0` Edits Verified Pre- & Post-Ship):**
  - `track-s261-transverse-interpretability/arm3c_innercv_curl_and_crossfamily/` `tree_sha256 = 5c2c7b3c288d665b2c9996ccf50017dd780728b1621cb6c6e8e774b0a0168079` (**MATCH** pre- and post-ship)
  - `track-s261-transverse-interpretability/` `tree_sha256 = 75ae2d7b412fb223cdc04c6eae13075ebc7bae129d8d97639aef4de1888e0547` (**MATCH** pre- and post-ship)

---

## 1. Public Pre-Flight & CodeQL Default-Setup Guard (`SOP-14`)

| Repository | `isPrivate` | License | `code-scanning/default-setup` | Action Taken |
| :--- | :---: | :---: | :---: | :--- |
| `Moissanite-Labs/transverse-interp` | `false` | `MIT` | `not-configured` | Preserved custom `.github/workflows/codeql.yml` (`python` + `actions`, zero SARIF conflict) |

---

## 2. Packaged Arm 3C Summary (`cross-family-stitching/`, Honest Negative Results Preserved)

- **Clean Public Export (`10` files, `0` internal IDs/host paths/weights):**
  - Stripped internal expedition identifiers (`Track S*`, `EXP-Q*`, `Q129*`, `KG_*`, `SOP-*`, `CS-*`, `K-0*`, `AUDIT-*`, `PREREG_Q*`, `PRIOR_ART_*`, `#4xxx/#5xxx`, `expedition/track-`, `host_resource_guard`, `/home/*`) while preserving 100% of measured empirical arrays, metrics, runtime, NVML telemetry, and deterministic verdict/report parity.
  - Replaced the old "pending audit" `tr_eap` steering confound note and Arm 3C roadmap entry in root `README.md` with the sealed `cross-family-stitching/` results (`Part C1` `tr_eap` confound isolated: `tdt_skew_curl` `0.0–8.3%`, `EAP` clears `3` cells `Holm p = 0.0045`, `max util_cap KL = 0.1498`; `Part C2` zero-shared-init `Gemma-4-E2B <-> Qwen2.5-1.5B`: `sR` `R^2 = 0.1956/0.1938` vs `W_lin` `0.9292/0.6630`, strict `k<m` `P_obl` `0.8800/0.5086`, FP self-swap `100.0%` vs LT `3.1%`, `Q->G` `d13` `KL = 0.1678 / 93.0%` Top-1, `mKNN` vs FP swap `rho_s = -0.479 / -0.397` with NW-HAC/block-perm/circ-shift p-values and `0/20` `D_skew`/`D3` gap-tracking predictors passing).
- **Updated Repo Harness & CI:** Added `cross-family-stitching/` required files to `tests/test_repo_hygiene.py`, added `cross-family-stitching/verify_cross_family.py --check --test` to `tests/run_checks.py` (`make verify-arms`), updated `Makefile` `clean` and `.github/workflows/ci.yml`.

---

## 3. Local & Live GitHub Actions Verification Matrix

- **Local `aletheia audit-check` (`$HOME/Projects/transverse-interp --safety-scan --include-host-hygiene`):** **`PASS`** (`84` files scanned, `9` `.py`, `28` `.json`; `0` CRLF, `0` `__pycache__`, `0` host/secret leaks, `0` syntax errors, `0` bare asserts, `0` unseeded RNG warnings, `0` JSON errors, `0` safety findings).
- **Local `make test-hygiene` (3x `-I` parity):** **`PASS`** (`84` files, `28` JSON, `19` Lean, `9` `.py`, `0` failures).
- **Local `make test-theory` (3x `-I` parity):** **`PASS`** (`23` tamper + `6` R5 scientific controls).
- **Local `make verify-arms` (3x `-I` bit-identical across all `4` empirical arms + empty-`HOME` zero-HF-cache check):** **`PASS`** (`cross-family-stitching/verify_cross_family.py --check --test` = `6010 B` bit-identical, `31/31` R5 PASS, `G4_RUNTIME_NVML_HYGIENE = PASS`, `overall_pass = false`, `FAIL_INTEGRITY_OR_NULL_COLLAPSE`).
- **Live GitHub Actions CI (`main @ 3a6b587a41a514b4b96f1b15d7ff626fe0ab8fb2`): `7 / 7` jobs GREEN**
  - **Transverse Interp Verification CI** (https://github.com/Moissanite-Labs/transverse-interp/actions/runs/47008663610): **`success`** (`hygiene-and-theory-python` 3.11 / 3.12 / 3.13, `lean436-formal-kernel`, `empirical-arms-cpu-verify` all `success`).
  - **CodeQL** (https://github.com/Moissanite-Labs/transverse-interp/actions/runs/47008663633): **`success`** (`Analyze (python)`, `Analyze (actions)` both `success`).

---

## 4. Key Anchored File SHA-256 Digests (`main @ 3a6b587a41a514b4b96f1b15d7ff626fe0ab8fb2`)

- `README.md`: `a9f9cb0ddf411f4e78f946de75236c6ee985f5e1849deb7ce4e67b4f9515267f`
- `tests/run_checks.py`: `2463ff505cd0117dd157425fe06e983e841712ba715ef7376fe163be94cf2299`
- `tests/test_repo_hygiene.py`: `fd97296fa2bb1a9e806c578f8b70725863bd83d152ac4a45b9383961edaaee0d`
- `cross-family-stitching/PROTOCOL.md`: `3936f0580276bfce7e7a20fbf4bf3cbc79c4956a2577fe42466cd65f783f47e3`
- `cross-family-stitching/verify_cross_family.py`: `45376783331c816d7f3eb76711869f5f2b182b2ac61656a4f38faab5026e6961`
- `cross-family-stitching/verdict.json`: `1fbd03b5ea3d44bb8d903892b7582b08a0982315c765f38809da66e84e3df943` (`payload_sha256: fa5ebfd6e825a55354c8b18748626c7ef7ca871d5cea6b9bffcbe8e56617c5b2`)
- `cross-family-stitching/REPORT.md`: `2dfa8589ac70f84d67fef5835095c9b7c01b13898e5184081e650579917231b5`

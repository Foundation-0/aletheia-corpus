# External Cross-Family Pre-PR Delta Audit: `aletheia-s115-silisense` (`AUDIT-215-STAGE-DELTA`)

- **Audit Date (UTC):** 2026-11-26
- **Audited Repository & Commit:** `publish/aletheia-s115-silisense` on branch `feat/evidence-track-s115-silisense` (`HEAD: efc2dab65a3daf8af453eedb52c513aedc4d4618`, target base `origin/main @ b8d4b3fb52a023767ba76090f7cfb60ef75d3e72`, delta `b8e415878708..efc2dab65a3d`, `5` modified files `+40/-23`)
- **Workspace Mirror Check:** `diff -ru` vs `track-s115-silisense-chip-feedback/` shows `0` differences across all `12` shipped files (only extra untracked-to-PR `SILISENSE_STANDALONE_ARCHITECTURE.md` in working folder)
- **External Verifier Cohort (`SOP-11` Zero-Model-Pollution Prompts Used Throughout):**
  1. **Anthropic Claude (`claude 2.1.332`, `--permission-mode dontAsk --effort medium`):** Completed `6,478 B` full diff + JSON/Python cross-check (`CLAUDE_RC=0`, `16` -> `28` turns)
  2. **Mistral Vibe (`vibe 3.1.4`, `--model zai-glm-5-3`, unified session `46e81cf1-9fc2-8dbe-de09-b8dce01ba756`):** Completed `7,895 B` full diff + JSON/Python reconciliation (`VIBE_RESUME_RC=0`)
  3. **Qwen Code (`qwen 0.28.4`, `-m qwen4-max --approval-mode plan`, session `4999efd8-763a-4678-b506-ea93684c6c81`):** Static-only inspection (`plan` blocked shell execution and hit compact 1-line JSON read limit at wall timeout `RC=55`, independently corroborating `evaluate_five_gate_ratchet()` line extent `388-429/430` and `1e999` overflow note)
- **Overall Pre-PR Push Verdict:** **`NEEDS_FIX`** (minor doc/disclosure + 1-line test fixes; **code, statistics, hashes, runtime telemetry, and pure-stdlib audit are `100%` sound and verified**)

---

## 1. Prior Findings (`AUDIT-215-STAGE-EXT`) Closure Verification

All `4` items from the prior audit (`b8e415878708`) were verified cleanly resolved in `efc2dab65a3d`:

1. **`B1_prev` (`README` <-> `REPORT` Disclosure Parity) — CLOSED:** `REPORT_S115_SILISENSE_GPU_EVAL.md` lines `4-5` and `90-99` (`§3.4–3.7`) now mirror all disclosures from `README.md` lines `20-23`:
   - Pre-staging non-git workspace execution (`mlos_zone_b_s115_mode1.json` `"git_head": null` & unprivileged CLI `"power_limit_w": null`, while NVML `hardware_sampler_info.enforced_power_limit_w` records `90.0 W`);
   - Cross-track dependency & repo pins (`s107_models.py` `#105`, `cu_sha256: 15f9b3a2...` `#111`, companion standalone `Moissanite-Labs/holosphere@42acf10c42a7` & `Moissanite-Labs/silisense@b549354396a8`, Issue `#1`);
   - Deterministic seeded synthetic workload (`VOCAB_SIZE = 260`, seeds `[42, 137, 2026]`) and online `frame64_merkle_sha256` summary policy (`AV=0`; raw `64 B` time-series traces non-reconstructible from JSON alone);
   - Complete `12`-file shipped manifest and pure-stdlib (`audit` / `silisense`) vs `numpy`/`scipy` (`profiler` / `autotuner` / `@unittest.skipUnless`) split.
2. **`N1_prev` (`H15c` 6th-Decimal P-Values) — CLOSED:** `REPORT_S115_SILISENSE_GPU_EVAL.md:70-72` now matches `s115_silisense_certificate.json` bit-for-bit (`0.163748 / 0.298365`, `0.107652 / 0.248925`, `0.500995 / 0.570332`).
3. **`N2` (`_reject_nonfinite_json_constant`) & `N3` Clarifications — CLOSED:** `NaN`, `Infinity`, and `-Infinity` in JSON inputs loaded via `_load_json_dict` deterministically fail closed with `S115AuditError("MALFORMED_JSON")` (`rc = 2`). Power limit (`90.0 W`), Pair-0 exemplar (`10.1993s -> 1.6195s`, `66.58862 -> 11.15644 mJ/tok`), and 3-seed mean sustained `EDP` (`0.190125..0.194143`) reconcile `1:1` with `s115_live_gpu_results.json`.
4. **SHA-256 Digest Chain — VERIFIED INTACT:**
   - `PREREG_S115_SILICON_PHYSICS_FEEDBACK_OPTIMIZER.md`: `4787a4f407bb09b440c19190a24e89fead862ba9cec96edd68e5d222e0f0dc75`
   - `REPORT_S115_SILISENSE_GPU_EVAL.md`: `afb2aeeafb94fd0214acf814060dcf38760d869b0724a98e5f8228040c058bb3`
   - `s115_silisense_certificate.json` file / `cert_sha256`: `b165cc2139e7d2d8a2eba78815e96174489a53ed8f2cb15bd9ae1ff5cd7ebeb6` / `938d8ee6d8421bc28ebd907a19b5aa144770b3f3502751544f30a0508dd73d67`
   - `s115_silisense_audit.py`: `549fcca1fe44e0445e1254fc6c8ea1675a304ce35374dbd4aaaab3a532145baf`
   - `test_s115_silisense_audit_r5.py`: `0da1319f52284bc1c3fa130841b14308fc27c7322c0d98be6490c19c4cba8bb2`
   - `README.md`: `5617535bfd08bb9839fe965dea0b3fec3bc402d5080ef369c17cb673e0f54d9c`

---

## 2. Newly Uncovered Delta Defects (`NEEDS_FIX`)

1. **`B1` (Blocking Scientific/Wording Disclosure — `claude` catch, verified in `s115_live_gpu_results.json`):** **`five_gate_ratchet_vs_tps` Returned `accepted = false` on `3/3` Seeds (Including Optimal Seed `42`) & Omitted `G3` Failures**
   - **Evidence in `s115_live_gpu_results.json` (`h15c.sustained_runs`):**
     - **Seed `42`** (`cfg_sm86_mb16_ga1_ckpt0`, **`edp = 0.18369717`**, `edp_rel_gain_exact_q = "30313/214010"` / `+14.16%` gain): `G1=true, G2=true, G3=true, G4=true, G5_quotient_fork_shock_ceiling=false` (`max_shock_z = 150.3678`) -> **`accepted: false`**.
     - **Seed `137`** (`cfg_sm86_mb16_ga1_ckpt1`, `-127060/192961`): `G1=true, G2=false, G3_no_thermal_or_throttle_gaming=false, G4=true, G5=false` (`184.6071`) -> **`accepted: false`**.
     - **Seed `2026`** (`cfg_triton_mb8_ga2_ckpt0`, `-145997/87729`): `G1=true, G2=false, G3_no_thermal_or_throttle_gaming=false, G4=true, G5=false` (`336.8523`) -> **`accepted: false`**.
     - Across all `9/9` sustained runs, `max_shock_z` ranges `150.3678..336.8523` (`>> 3.5 = Fraction(7,2)`), so **`G5` failed on `100%` of runs** under Mode-1 `OBS-S115-01` NVML ZOH.
   - **Defect in Docs (`README.md:16`, `REPORT_S115_SILISENSE_GPU_EVAL.md:18, 74`):** Summarizing this as `"caught and rejected (accepted = false, 2/2)"` / `"G2 = false, G5 = false, preventing any degraded kernel selection..."` hides that `accepted = false` fired **`3/3`** times (including falsely rejecting optimal Seed `42` via `G5`), and omits **`G3 = false`** on Seeds `137`/`2026`.
   - **Required Fix:** Disclose honestly in `README.md:16` and `REPORT_S115_SILISENSE_GPU_EVAL.md:18, 74` that the ratchet returned `accepted = false` on **`3/3` seeds** (under Mode-1 NVML ZOH, `G5` failed `100%` of runs including optimal Seed `42`'s `+14.16%` pick, while `G2` and `G3` specifically rejected the `2/2` degraded picks on Seeds `137` and `2026`).

2. **`B2` (Blocking Citation Error — Converged Across `claude`, `zai-glm-5-3`, & Static `qwen4-max`):** **`evaluate_five_gate_ratchet()` Line Range Cited as `388-427` Instead of `388-429`**
   - Verified directly in `s115_live_gpu_eval.py:388-430`: `def evaluate_five_gate_ratchet` starts at line `388` and its return dict closes at line **`429`** (`428` is `"tail_drift_exact_q"`).
   - Update **`README.md:16`**, **`REPORT_S115_SILISENSE_GPU_EVAL.md:18`**, and **`REPORT_S115_SILISENSE_GPU_EVAL.md:74`** from `388–427` to `388–429`, then re-run `s115_silisense_audit.py --write` to update `report_sha256` + `cert_sha256` and sync `README.md`.

3. **`N1` (Non-Blocking Clarity Fix — Converged Across `claude` & `zai-glm-5-3`):** **`31σ–446σ` Attribution in `H15a` Scorecard Cells (`README.md:14`, `REPORT_S115_SILISENSE_GPU_EVAL.md:16`)**
   - `31.1956 .. 446.4987` (`18` rows) is the **`H15c` calibration** `|z_a3|` range, whereas `h15a` (`36` paired arms) spans **`0.1183 .. 211.8732`**. Qualify `README.md:14` and `REPORT_S115_SILISENSE_GPU_EVAL.md:16` cleanly (e.g., `H15a` `0.12σ–211.9σ`, `H15c` calibration `31σ–446σ`).

4. **`N2` (Low-Risk Robustness Notes — Converged Across External Reviewers):**
   - `test_s115_silisense_audit_r5.py:120-123` comment states `(NaN / Infinity)` while testing only `NaN` and checking only `rc == 2` (recommend also testing `"Infinity"` and `"-Infinity"` and asserting `"MALFORMED_JSON"`).
   - Overflow float literals such as `1e999` bypass `parse_constant` (`float('inf')` via JSON float parser); downstream `_as_float` (`BAD_NUMBER` `rc=2`) and `_canonical_bytes(..., allow_nan=False)` still fail closed, though an unvalidated key inside `_verify_inner_hash` would fail with untyped `ValueError` (`rc=1`) unless `parse_float` also guards `math.isfinite`.

---

## 3. Deterministic Execution & Hygiene Verification (`efc2dab65a3d`, `CUDA_VISIBLE_DEVICES=""`)

All local checks ran CPU-only with `PYTHONDONTWRITEBYTECODE=1` and verified `PRE == POST SHA-256` (`12/12 OK`) and `git status --short --ignored` empty (`DIRTY_COUNT=0`):
- **`s115_silisense_audit.py --check` (repo-root & track-dir) and `--standalone --json` (`-I -B ×3`):** **`PASS` bit-identical ×3** (`cert_sha256 = 938d8ee6...`, standalone SHA `b165cc21...`).
- **`/usr/bin/python3 -I -B test_s115_silisense_audit_r5.py`:** **`5/5 OK`** (`0` skips, pure stdlib). *(Note: `-m unittest -v test_s115_silisense_audit_r5.py` under `-I` raises `ImportError` because `-I` omits `.` from `sys.path`; running the test script directly cleanly inserts `_HERE`.)*
- **`/usr/bin/python3 -I -B test_s115_r5.py`:** **`OK (skipped=7)`** (stock stdlib skip guard) and **`8/8 OK ×3`** under GPU-env Python (`CUDA_VISIBLE_DEVICES=""`, `40-47s` per run).
- **`tests/run_all.py` ×3 + `/dev/*` Open-Spy (`-I -B`):** **`188/188 OK ×3`**, **`13/13` internal mutator**, **`DEVOPENS = 0 ×3`**.
- **`aletheia mutate s115_silisense_audit.py`:** **`128 / 128` (`100.0%`, `survived = 0`)**, including `M004` on the updated `except (OSError, UnicodeDecodeError, ValueError):` handler.
- **`aletheia audit-check` (staged dir + 3 CPU scripts, `--strict-ancestors --safety-scan --strict-unseeded`):** **`PASS`** (`files=12`, `r4=3/3`, `crlf=0, pycache=0, leak=0, bare_assert=0, unseeded=0, json_err=0, safety=0, ancestors=0`; omitting `s115_live_gpu_eval.py` which requires CUDA `[ERR_NO_CUDA]` under `CUDA_VISIBLE_DEVICES=""`).
- **`git merge-tree --write-tree origin/main HEAD` & DCO:** **`RC=0`**, DCO `Signed-off-by` present.

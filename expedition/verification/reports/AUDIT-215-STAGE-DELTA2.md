# External Cross-Family Pre-PR Delta2 Sign-Off: `aletheia-s115-silisense` (`AUDIT-215-STAGE-DELTA2`)

- **Audit Date (UTC):** 2026-11-26
- **Audited Repository & Commit:** `publish/aletheia-s115-silisense` on branch `feat/evidence-track-s115-silisense` (`HEAD: 80aa592a9896ec0f32b912312d893bb4541e4ce2`, base `origin/main @ b8d4b3fb52a023767ba76090f7cfb60ef75d3e72`, delta `efc2dab65a3d..80aa592a9896`, `5` modified files `+32/-15`, `git merge-tree --write-tree origin/main HEAD` `RC=0`, DCO `Signed-off-by` present)
- **Workspace Mirror Parity:** `diff -ru` vs `track-s115-silisense-chip-feedback/` shows `0` differences across all `12` shipped files (only extra non-shipped `SILISENSE_STANDALONE_ARCHITECTURE.md` in working folder)
- **External Verifier Cohort (`SOP-11` Zero-Model-Pollution Prompts Used Throughout):**
  1. **Mistral Vibe (`vibe 3.1.4`, `--model zai-glm-5-3-flash`, unified session `9d29dbbb-af2b-64c0-b774-ae22c2f89bc9`):** Completed `2,462 B` delta sign-off (`VIBE_D2_RESUME_RC=0`) -> **`PASS`**
  2. **Hermes Agent (`hermes v0.23.4`, `hermes chat --oneshot -Q`, session `local-24554406242e7f8accc8961f7dfeeed5dec55ac4fab324fb1736ef3823db44c4`):** Completed `3,751 B` independent delta verification (`HERMES_D2_RC=0`) -> **`PASS`**
- **Overall Pre-PR Push Verdict:** **`PASS`** (Ready for `Foundation-0/aletheia` Ready PR push)

---

## 1. Closure Verification of All `AUDIT-215-STAGE-DELTA` Items (`B1`, `B2`, `N1`, `N2`)

Both external verifiers independently verified against `s115_live_gpu_results.json`, `s115_live_gpu_eval.py`, `s115_silisense_audit.py`, `s115_silisense_certificate.json`, `test_s115_silisense_audit_r5.py`, `REPORT_S115_SILISENSE_GPU_EVAL.md`, and `README.md`:

1. **`B1` (`five_gate_ratchet_vs_tps` `3/3` Rejected & `G3` Disclosure) — CLOSED:** `README.md:16` and `REPORT_S115_SILISENSE_GPU_EVAL.md:18, 74-76` now accurately state that `evaluate_five_gate_ratchet()` returned **`accepted = false` on all `3/3` seeds** because `OBS-S115-01` `~10 Hz` NVML ZOH stepping drove `max_shock_z = 150.3678..336.8523` (`>> 3.5 = Fraction(7,2)`, tripping `G5 = false` on `9/9` sustained runs including optimal Seed `42` `cfg_sm86_mb16_ga1_ckpt0` `+14.16% = 30313/214010` where `G1..G4 = true`), while **`G2_sustained_edp_gain = false` AND `G3_no_thermal_or_throttle_gaming = false`** additionally rejected the `2/2` degraded picks on Seeds `137` (`-127060/192961`) and `2026` (`-145997/87729`).
2. **`B2` (`evaluate_five_gate_ratchet()` Line Range) — CLOSED:** All citations (`README.md:16`, `REPORT_S115_SILISENSE_GPU_EVAL.md:18, 74`) updated to exact **`s115_live_gpu_eval.py:388–429`**.
3. **`N1` (`|z_A3|` Range Attribution) — CLOSED:** Qualified cleanly in `README.md:14` and `REPORT_S115_SILISENSE_GPU_EVAL.md:16, 86` against raw arrays (`0.1183..211.8732` -> `0.12σ–211.9σ` across the `36` `H15a` paired arms; `31.1956..446.4987` -> `31.2σ–446.5σ` across the `18` `H15c` calibration rows).
4. **`N2` (Non-Finite Constants + Float Overflow Fail-Closed) — CLOSED:** `_parse_finite_json_float` (`parse_float`) and `_reject_nonfinite_json_constant` (`parse_constant`) in `s115_silisense_audit.py:112-125` reject `NaN`, `Infinity`, `-Infinity`, `1e999`, and `-1e999` with `S115AuditError("MALFORMED_JSON")` (`rc = 2`) while preserving finite `0.0`, subnormals (`5e-324`), `1e308`, and large exact ints; `test_s115_silisense_audit_r5.py` `test_01` exercises all `4` malformed literals and asserts `rc == 2` and `"MALFORMED_JSON"` in stderr. *(Non-blocking note recorded by Hermes: `1e-320`/`-0.0` are validated as accepted via the normal-JSON runtime/cert checks rather than an explicit unit test line.)*

---

## 2. Updated Cryptographic Digest Chain & Local CPU Gate Receipts (`CUDA_VISIBLE_DEVICES=""`)

- **Updated Artifact SHA-256s (`80aa592a9896`):**
  - `REPORT_S115_SILISENSE_GPU_EVAL.md`: `6b3637ca0678bc206ba8d0b92198e5342dbaeba45bccac83d501962ebeb9b6bf`
  - `s115_silisense_certificate.json` file / `cert_sha256`: `1729ec524ea3cb59d47882756797e5a584bd110cbdd8e8e160f777fe2194a3d9` / `e4f5322558895362d6a44eebca3f41a0423ad2505d1818600b746630069b9bd4`
  - `s115_silisense_audit.py`: `5b12fd957922bff9ec90dd16ba73c56a186a6b187a7081f450feacb0e93ff3e3`
  - `test_s115_silisense_audit_r5.py`: `62c1c286d5f7ad1fae41f783a92d5bc77235616084ccfb03149b1dcb1041794f`
  - `README.md`: `bd773bf1d4207638ccfd25133c4322e4db0a2b43adf9efb5502ac8198d2fc464`
- **All Deterministic CPU Gates GREEN (`PRE == POST SHA-256` `12/12 OK`, `DIRTY_COUNT=0`):**
  - `s115_silisense_audit.py --check` & `--standalone --json` (`-I -B ×3`): **`PASS` bit-identical ×3** (`cert_sha256: e4f53225...`, standalone SHA `1729ec52...`).
  - `/usr/bin/python3 -I -B test_s115_silisense_audit_r5.py` (`×3`): **`5/5 OK ×3`** (pure stdlib).
  - `/usr/bin/python3 -I -B test_s115_r5.py` (`×3`): **`OK (skipped=7) ×3`** (stock stdlib `@unittest.skipUnless`).
  - `tests/run_all.py` + `/dev/*` Open-Spy (`-I -B`): **`188/188 OK`**, **`13/13` internal mutator**, **`DEVOPENS = 0`**.
  - `aletheia mutate s115_silisense_audit.py`: **`129 / 129` (`100.0%`, `survived = 0`)**.
  - `aletheia audit-check` (staged dir + 3 CPU scripts, `--strict-ancestors --safety-scan --strict-unseeded`): **`PASS`** (`files=12`, `r4=3/3`, `crlf=0, pycache=0, leak=0, bare_assert=0, unseeded=0, json_err=0, safety=0, ancestors=0`).

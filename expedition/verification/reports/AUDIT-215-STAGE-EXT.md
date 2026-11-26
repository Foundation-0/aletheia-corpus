# External Dual-CLI Stage Audit (`AUDIT-215-STAGE-EXT`) — `publish/aletheia-s115-silisense` (`b8e41587`)

- **Audit ID:** `AUDIT-215-STAGE-EXT` (`#3292` — Staged `Foundation-0/aletheia` `Track S115` PR Branch)
- **Date (UTC):** `2026-11-26`
- **Target:** `publish/aletheia-s115-silisense/` (`feat/evidence-track-s115-silisense @ b8e415878708810c285b3de3dfd259e6b9094d85`, off `origin/main @ b8d4b3fb52a023767ba76090f7cfb60ef75d3e72`, `12` additive files `+6,698/-0` under `evidence/track-s115-silisense-chip-feedback/`, `12/12` `100644`, `DCO=1`, `git merge-tree RC=0` -> `a4748c0c150718364e20b86c73be7f71eedb635c`)
- **External Verifier Provenance (`SOP-11` Zero-Model-Pollution Prompts, CPU-Only):**
  - **Verifier 1 (`qwen 0.28.4 -m qwen4-max --approval-mode plan --advisor off`):** Read-only static/statistical/PREREG/disclosure audit (`session 67e99b0f-22c3-4d38-b6b1-41111badf468`, recovered `9,945 B` report after `320s` `RC=55` stream cutoff) -> **`NEEDS_FIX`** (`B1` PR-disclosure omission in `REPORT` + `N1–N10`).
  - **Verifier 2 (`vibe 3.1.4 --model zai-glm-5-3-flash`):** Red-team tamper probes (`NaN`, gate flip, PREREG tamper, Zone-B unclean/anomaly injection, symlink), 3-mode `-I` pure-stdlib CI `@unittest.skipUnless` verification (`OK (skipped=7) ×3` stdlib + `8/8 OK ×3` venv + `188/188 OK ×3` `run_all.py`), & black-box `audit-check` (`session a4ffc72f-6e66-a755-fb68-46918dcb86bf`).
  - **Independent Cross-Verification:** Direct CPU-only `-I ×3` checks (`s115_silisense_audit.py --check`, `test_s115_silisense_audit_r5.py`, `test_s115_r5.py`, `tests/run_all.py` `188/188` w/ `builtins.open`/`io.open`/`os.open` spy `DEVOPENS=0`, `norm_sha=08e700d85fa2906f`), `aletheia mutate --guards require_ok --max-mutants 0` from track dir (**`128/128 = 100.0%`**, `survived=0`, `passed=True`), `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded --scripts ...` (**`PASS`**), and `12/12` pre/post SHA-256 unchanged (`POST_SHA256_MISMATCHES=0`, `git status --short --ignored` empty).
- **Joint Verdict:** **`NEEDS_FIX`** (**`1` Low-Effort PR-Disclosure Gap `B1` + `N1` 6th-Decimal `REPORT` Alignment Before Opening PR; ALL Runtime, Security, Mutation, & CI Gates `100%` GREEN**)

---

## 1. Blocking PR-Readiness Finding (Pre-Push Close Needed to Match `#111` Review Standard)

### `B1` — `REPORT_S115_SILISENSE_GPU_EVAL.md` omits four PR disclosures that currently exist in `README.md:20–23` only
Independent cross-check confirms `README.md:20–23` already includes all four reviewer disclosures, whereas `REPORT_S115_SILISENSE_GPU_EVAL.md` omits them (the exact pattern flagged in recent upstream `Foundation-0/aletheia#111` review feedback):
1. **`"git_head": null` & non-git pre-staging execution disclosure** (`README.md:20` present -> missing in `REPORT`, even though `mlos_zone_b_s115_mode1.json` is cited at `REPORT:5`).
2. **Synthetic deterministic workload (`VOCAB_SIZE = 260`, seeds `[42, 137, 2026]`) & online `frame64_merkle_sha256` summary policy (`AV=0`)** (`README.md:22` present -> `VOCAB_SIZE`/`frame64_merkle_sha256`/synthetic summary policy absent in `REPORT`).
3. **Cross-track kernel & model provenance (`s107_models.py`, `cu_sha256: 15f9b3a2cd55752edc24e33664f8c6a3d60a8ade24036345ef7ebdc9def1f79f`, companion `Moissanite-Labs/holosphere@42acf10c42a7` & `Moissanite-Labs/silisense@b549354396a8`)** (`README.md:21` present -> absent in `REPORT`; `:90` mentions only temp `/tmp` `libsu2_holonomy_scan_sm86.so`).
4. **Complete `12`-file shipped bundle manifest** (`README.md:23` present -> absent in `REPORT`).

**Fix Required Before PR Push:** Mirror those 4 disclosures cleanly into `REPORT_S115_SILISENSE_GPU_EVAL.md` (aligned with the `README.md:20–23` facts), align `N1` below, re-run `python3 -I -B s115_silisense_audit.py --write` to update `report_sha256` + `cert_sha256` inside `s115_silisense_certificate.json`, and re-verify `--check` + `test_s115_silisense_audit_r5.py` + `audit-check`! *(Note: `REPORT_S115_SILISENSE_GPU_EVAL.md` is NOT SHA-256-pinned by `PREREG`, only by the regenerated `s115_silisense_certificate.json` `report_sha256` field.)*

---

## 2. Non-Blocking Nits (`N1–N7`)

- **`N1` — `REPORT:70–72` `h15c` 6th-decimal p-value rounding drift vs canonical `s115_silisense_certificate.json:166–182` (`<= 1.7e-5`, zero impact on verdicts):**
  - `EDP vs Scalar-TokPerSec`: cert `0.163748 / 0.298365` (`:166–167`) vs `REPORT:70` `0.163740 / 0.298366`.
  - `EDP vs MeanWatt`: cert `0.107652 / 0.248925` vs `REPORT:71` `0.107660 / 0.248927`.
  - `Tail drift vs MeanWatt`: cert `0.500995 / 0.570332` (`:176–177`) vs `REPORT:72` `0.501011 / 0.570349`.
  - **Recommend:** Fix simultaneously alongside `B1` before regenerating `s115_silisense_certificate.json`.
- **`N2` — Typed vs untyped `NaN` fail-close & `--check` symlink behavior (`s115_silisense_audit.py:96,108,801–808`):**
  - Injecting `NaN` into `s115_live_gpu_results.json` fails closed (`rc=1`, never PASS), raising raw `ValueError` inside `json.dumps(..., allow_nan=False)` (`_canonical_bytes:96`) rather than `S115AuditError` (`rc=2`) because `json.loads` accepts `NaN` cleanly without `parse_constant`; adding `parse_constant` rejection converts it to typed `rc=2`.
  - Untampered symlink pointing to `s115_silisense_certificate.json` passes `--check` (`rc=0`); content-changing tampers all reject (`INNER_HASH_MISMATCH` `rc=2`).
  - Also note `--check` resolves relative arguments beneath `args.track_dir` (`:803–804`), so running `s115_silisense_audit.py --check s115_silisense_certificate.json` from repo root works as documented in `README.md:28` (`rc=0`), whereas passing a duplicated `evidence/...` relative path fails `[MISSING_JSON]` (`rc=2`).
- **`N3` — Cross-document precision/provenance clarity (`REPORT` & `README`):**
  - `FiveGateAntiGoodhartRatchet` (`evaluate_five_gate_ratchet()` at `s115_live_gpu_eval.py:388–427`) is checked inside `s115_live_gpu_eval.py` and raw results, not recomputed by `s115_silisense_audit.py` / `s115_feedback_autotuner.py`.
  - Clarify `s115_silisense_profiler.py` & `s115_feedback_autotuner.py` are benchmark/eval modules importing `numpy`/`scipy` (`PREREG §4` zero-`torch`/zero-`holosphere` invariant holds cleanly), while `s115_silisense_audit.py`, `test_s115_silisense_audit_r5.py`, and the standalone `Moissanite-Labs/silisense@b549354` library are pure stdlib; clarify `0.1837` (seed-42 EDP) vs `0.1885–0.1941`, `6.30x`/`5.97x` (seed-42 pair-0 exemplar vs aggregate), `|z_A3|` range scopes (`31σ–446σ` vs `132σ–296σ`), and `90.0 W` coming from `hardware_sampler_info.enforced_power_limit_w` rather than `mlos_zone_b`.

---

## 3. Verified Passing Gates (`100%` Green Across Hardware Integrity, R1–R5, CI, Mutation & Hygiene)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Git & `git merge-tree`** | `origin/main @ b8d4b3fb52a0 .. HEAD @ b8e415878708` | `12/12` files `100644` (`+6,698/-0`), `DCO=1`, **`merge-tree RC=0`** (`a4748c0c150718364e20b86c73be7f71eedb635c`) |
| **Literal Verdicts & Fail-Closed Traps** | `s115_silisense_audit.py` + R5 tamper probes (`PREREG` hash, gate flip, `clean_hardware_run=false`, `anomalies=["throttle"]`, verdict flip) | `H15a=FALSIFIED, H15b=FALSIFIED, H15c=FALSIFIED` (`n2_claims=0`); all content/verdict/receipt/PREREG tampers **`rc=2 S115_AUDIT_FAIL`**; `telemetry-only` `checked_open_calls=68`, **`0` sensor violations/camera/audio/ir opens** |
| **Repo-Root & Track `--check` + `--standalone` (`×3 -I`)** | `/usr/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`rc=0` ×3 bit-identical** (`--check` stdout `79ac617b794724e6...`, `--standalone --json` `4215e998196faab9...` == on-disk cert) |
| **Pure-Stdlib Audit R5 (`×3 -I`)** | `test_s115_silisense_audit_r5.py` | **`5/5 OK ×3`** (`0` skips, `0` non-stdlib imports) |
| **Track R5 Pure-Stdlib CI Guard (`×3 -I`) & Full `numpy`/`scipy` (`×3`)** | `test_s115_r5.py` under stock `/usr/bin/python3 -I` AND `.venv` | Stock `/usr/bin/python3`: **`rc=0`, `8 tests`, `OK (skipped=7)` ×3** (validates `@unittest.skipUnless(_HAS_NUMPY_SCIPY)` cleanly); `.venv`: **`8/8 OK, skipped=0` ×3** |
| **Upstream Full Suite (`×3 -I`) w/ Syscall Spy** | `tests/run_all.py` wrapped by `builtins.open`/`io.open`/`os.open` sensor spy | **`188/188 OK ×3`**, **`DEVOPENS = 0` ×3**, timing-normalized stdout bit-identical (`08e700d85fa2906f`) |
| **Mutation Gate (`aletheia mutate`)** | Track-dir `s115_silisense_audit.py` (`--guards require_ok --max-mutants 0`) | **`128 / 128 KILLED (100.0%, survived=0, passed=True, null_mutant="passed")`** *(note: must invoke relative to track-dir so `_HERE` loads sandboxed mutant rather than repo sibling)* |
| **Black-Box `aletheia audit-check`** | `audit-check evidence/track-s115-silisense-chip-feedback --strict-ancestors --safety-scan --strict-unseeded --scripts s115_silisense_audit.py test_s115_silisense_audit_r5.py test_s115_r5.py --json` | **`status = "PASS"`, `passed = True`** (`files=12, py=6, json=3, r4=3/3 PASS, bare_assert=0, unseeded=0, leak=0, safety=0, ancestors=0, crlf=0, pycache=0, symlink=0`) |
| **Post-Run Tree Integrity** | `git status --short --ignored` + `12/12` `sha256sum` | Empty status, **`POST_SHA256_MISMATCHES=0`** |

# `SOP-21` Rolling-Window Kaizen Scan #60 Report (`#5745..#5807`)

- **Worker / Role:** `@kaizen-v60` (`$HOME/.gemini/config/plugins/aletheia-research/profiles/kaizen-optimizer.md`, `SOP-21` / `CS-30` / `SOP-20`)
- **Date (UTC):** `2026-12-03` (`last_event_timestamp = 2026-12-03T04:50:08Z`)
- **Window Scanned:** Strictly `[watermark + 1 .. head]` — board `seq 5745..5807` (`63` new messages), coordinator transcript `lines 35928..36315` (`388` events, `step_index=36325`), and `38` newly visible `AUDIT_S*.md` reports (`217` pinned total); `489` new items scanned.
- **Safety & Boundaries:** Strictly CPU-only (`PYTHONDONTWRITEBYTECODE=1`, `0` GPU launches, `0` `__pycache__`), `0` edits to active/sealed tracks or `AGENTS.md` (`23,907 B < 24,000 B` untouched), and `$HOME/.cache/aletheia-snaps/s261_arm3e_audit/` (active `@council-q129-3e-r1`) untouched (`active_temp_count=1`, `orphaned_temp_count=0`).

---

## 1. `aletheia diagnose` Health Baseline

Running `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia diagnose $HOME/Projects/expedition --json`:
- **`overall_status`:** `RELAPSE_DETECTED` | **`health_score`:** `81.7` | **`alert_count`:** `3` | **`warning_count`:** `0` (`9/12` patterns `CLEAR`).
- **Active Alerts (All Historical Nov 20–21 Sealed Files, `0` New Relapses in `#5745..#5807`):**
  - `CS-05` (`risk_score=100`, `ALERT`): `verification/checks/check_015_aletheia_framework.py` (`2026-11-21`), `probes/fractals/{probe_all_n_theorem,probe_dn_fold_exact,probe_e8_spinor_fold}.py` (`2026-11-20`), `probes/gravity/probe4_witness_zeno_schur.py` (`2026-11-21`), `synthesis/optimal_inertia_rank.py` (`2026-11-21`).
  - `CS-10` (`risk_score=60`, `ALERT`): `verification/checks/check_031_audit040_aletheia_v12.py` (`2026-11-21` — adversarial check testing `scatter_reduce_('mean', include_self=False)`).
  - `CS-12` (`risk_score=60`, `ALERT`): `verification/checks/check_057_audit067_aletheia_v140.py` (`2026-11-21` — adversarial check testing `$` vs `\Z` digest regex).
  - All `8` files predate Scan #60 and remain sealed per `SOP-21` guardrails.

---

## 2. Detector Findings (`K-01..K-06`) — Baseline vs. Post-Fix

| Detector | Baseline Dry-Run (`Scan #60`) | Post-Fix (`Scan #60` Advanced) | Key Evidence & Root Causes |
|---|---|---|---|
| `K-01` | `MED` (`violation_count=0`, `AGENTS.md=23,907 B`) | `MED` (unchanged; `AGENTS.md` untouched) | Coordinator strictly clean (`173` tool events, `0` inline scripts/tracebacks/oversize board posts, max `2,944 B`/`22L`). `AGENTS.md` at `23,907 B` (`93 B` `< 24,000 B` cap, `> 23,500 B` warn). |
| `K-02` | `MED` (`peak=251,647`, `6` worker overflows) | `MED` (`0` unretired `[done]`) | Coordinator `peak_context_tokens=251,647` (`1` compaction, `82` high-token steps, `compact_recommended=false`, `0` quota warnings). `6` killed worker overflows (`scout-p374-halo` `528,341` / `31` bulk reads, `corpus-p107` `517,569` / `21`, `g0-e3-polymer-lean` `516,740`, `q129-arm3e-polymer` `514,294` / `12`, `g0-nimbus-sheaf-lean` `498,321`, `ship-ti-arm3c` `466,710`). |
| `K-03` | `MED` (`new_audits=0`, `brief_leak=1`, `recurring=1`) | `HIGH` (`new_audits=38`, `brief_leak=0`, `recurring=10`) | **Two scanner bugs fixed:** (1) `audit_glob` missed all `38` `AUDIT_S*.md` underscore reports (`S244`, `S250`, `S259..S265`); (2) `_has_brief_leak` misclassified `board#5803` scrub receipt (`580,251 unix_home_path ... 0 live_secrets_remaining`). Post-fix: `0` leaks, `6` clean `P0/P1/P2=0` / `DEFECTS: NONE` R2 passes exempted, `10` true recurring open patterns surfaced (`O_NOFOLLOW` `14`, `vacuous-or-sass-gap` `11`, `lean-interp-or-drift` `9`, `prose-drift` `7`, `stale-results` `6`, `bool==int` `5`, `ast-or-slot-bypass` `4`, `gate-or-state-bleed` `3`, `UnicodeDecodeError` `2`, `r5-self-throw-or-guard-mask` `2`). |
| `K-04` | `HIGH` (`env=15`, `cli=2`, `gpu_fail=1`, `churn=1`) | `HIGH` (`multi_delta=16`, `cli=6`, `env=15`, `gpu_fail=1`, `churn=1`) | `council-s264-r2:78` `vibe rc=3` (`Stopped: deadline` at `481.3s`) because `ext_worker_run.py` omitted `--thinking low` (`task-94` with `--thinking low --enabled-tools read_file` passed `rc=0`). `council-q129-3d-r2:104` hit `No module named 'numpy'` running `audit-check --scripts` via `/usr/bin/python3` instead of `.venvs/aletheia-gpu`. `scaffold-wc-opti:153` hit `file_size_limit_exceeded` on `AUDIT_LOG.md` omitting `--safety-max-file-bytes 33554432`. `scout-p374-halo` (`10`) & `corpus-p107` (`2`) hit `\"` `SyntaxError` in inline `-c`. `q129-arm3e-polymer` ran `--run-live-gpu x7` (`RuntimeError: expand(...)` in `inkling` + sibling `git` RAM squeeze `MemAvailable 1.90 GiB`). |
| `K-05` | `OK` (`miss_count=0`) | `OK` (`miss_count=0`) | Zero `CS-27`/`CS-28` misses in window. |
| `K-06` | `OK` (`active_temp=1`, `orphans=0`) | `OK` (`active_temp=1`, `orphans=0`) | `0` stalls, `0` OOM/runaway procs, `0` dead-PID `/dev/shm` dirs, `28` valid wait gaps. `$HOME/.cache/aletheia-snaps/s261_arm3e_audit/` active and preserved. |

---

## 3. Applied Fixes, Verification & Rollback (`fix_id = kaizen-c60`)

- **Backup Manifest:** `$HOME/.cache/aletheia-kaizen/backups/kaizen-c60/manifest.json` (`sha256: c24698256306b2f9b3e51a49aba8f8e0260dd42c533e8678791fe500ef10a69d`, `6` pre-edit backups).
- **Rollback Command:** `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/kaizen_session_scanner.py --rollback --fix-id kaizen-c60`

### Edited Files
1. `$HOME/.gemini/config/plugins/aletheia-research/scripts/kaizen_session_scanner.py` (`416,809 B -> 421,465 B`, `sha256: cbee3b3698cc9aaaaf7c21d98f7b7c8d0fb180449812780c9ac2e408336d404a -> 2d57e913f61d34b3ef275ba8d0a509bfc810e7fd88e8be009210eac048ae04d6`):
   - Extended `_AUDIT_DISP_LINE_RE`, `_AUDIT_ZERO_FINDINGS_RE`, `_AUDIT_OPEN_HEADING_RE`, `_AUDIT_OPEN_ITEM_RE`, and `_is_clean_zero_finding_audit()` with `_AUDIT_NONZERO_P_RE` and adjacent-line windows to recognize clean `P0: 0 | P1: 0 | P2: 0` and `PASS — DEFECTS: NONE` R2 audits (`0` diffs across all `179` previously pinned audits; `0` false exemptions on `P2 >= 1` reports).
   - Fixed `_has_brief_leak()` with `_BRIEF_LEAK_SCRUB_LINE_RE` + `_BRIEF_LEAK_ZERO_REM_RE` so `SECRET_SCRUB_RECEIPT` redaction summaries reporting `0 live_secrets_remaining` no longer false-positive (`board#5803`), while preserving positive leak alerts.
   - Added Cycle-60 self-test suite (`# 2am.`) covering `AUDIT[-_]S*` globs, `P0/P1/P2=0` clean exemptions vs `P2=2` open scans, and scrub-receipt isolation.
2. `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (`18,271 B -> 19,713 B`, `sha256: 85d6a48d627b83d7547dc258498f8fc59b211ffe251801cc11d0d94d81870bfc -> 401dfc0361163f18e3905792dffc03762d819c8fdfb080a7aff7b8583f10a1b1`):
   - Added `--thinking` and `--read-only` CLI options and defaulted `vibe` to `--thinking low` (preventing `council-s264-r2` `Stopped: deadline` `rc=3` stalls), placing `--thinking` and `--enabled-tools read_file` before `--prompt-file` so `--dry-run` summaries remain observable within `160` cols.
3. `$HOME/.gemini/config/plugins/aletheia-research/tests/test_context_hygiene.py` (`38,502 B -> 40,157 B`, `sha256: 1c55f8b9dc60179f824a1eb932f99f0dfd01110e85b44abfc744077d339d2af1 -> 9798a1920cdb15f229666223b07945b9530781a5d4221f8e1eb79f329947ef4d`):
   - Added `test_vibe_thinking_and_read_only_argv` verifying `vibe` `--thinking low` default, `--thinking` override, and `--read-only` flags across `vibe`, `muse`, `qwen`, and `claude`.
4. `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (`15,586 B -> 16,037 B < 16,384 B`, `sha256: 1b4a52258e76f4dda47ce11b073d36fbc830a17a05026b9cc2b4df4c8d1337ad -> 149bede22738c207eef47942bee8fb98aa5ea4188edca4204cc41d86a147e1b0`):
   - Mandated `$HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia audit-check <SINGLE_PATH> --scripts ...` on PyTorch/NumPy/SciPy tracks (preventing `No module named 'numpy'`) and synced `ext_worker_run.py --read-only` / `vibe --thinking low`.
5. `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (`8,737 B -> 8,944 B < 16,384 B`, `sha256: 1cd45e6f017b01751e1bf902c7d828e0503169b5f8205bd6a4ee86eeac9cc32d -> 23cff8b1ee8c9d154bb779d411afd6052485c0fd932959957d132e5b5d80e559`):
   - Mandated `--safety-max-file-bytes 33554432` (without `--include-host-hygiene` due to `L5496`) when running `audit-check` on full `AUDIT_LOG.md`, paired with `--include-host-hygiene` on isolated `audit_log_tail.md` (preventing `file_size_limit_exceeded`).
6. `$HOME/Projects/expedition/cartography/kaizen_watermark.json` (`26,983 B -> 32,578 B`, `sha256: 7dda9f034bb1429ffa0e3abb374ac61c569b61cfbd9cdc7bbccacdb8cb4ea00a -> ffc0d02d34f3a6f17fb609caaea60bfd4d71eb0d920cb7e7979f582168b5b224`):
   - Updated `audit_glob` to `"AUDIT-S1[6-9]*.md,AUDIT[-_]S2[0-9][0-9]*.md"` and advanced atomically to `scan_count=60`, `board_seq=5807`, `transcript_line=36315`, `transcript_step_index=36325`, `217` pinned audits.

### Verification Summary (`CPU-only`, `0` `__pycache__`)
- `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical parity **PASS**:
  - `kaizen_session_scanner.py --self-test` & zero-arg (`5dba67d2a4d8264c86abe746bf88bba20d05e88e1d0efca430ece74df2a389de`)
  - `worker_profile_loader.py --self-test` (`dc79f22a68307893e0e81296098e459476a6987198e02fe5d02b0598fa3e6f67`), `--role council-router` (`b2d7a78bdc7282e85c6820ab6a76933892a4d582fc832deb0d62435c6a04263a`), `--role shipper` (`3e049e3ac3d292d70eacb152b18a8161259a89c874eeaac323807b5440d65377`)
  - `ext_worker_run.py --cli vibe --read-only --dry-run` (`4c39a0662a935a161594ae496f4dc84c1bb9d102158cf457a33807a460f44a17`)
  - `post_compaction_reanchor.py --self-test` (`aletheia.post_compaction_reanchor.self_test.v1`)
  - `unittest discover -s tests -p test_context_hygiene.py`: **`56/56` tests PASS x `3` modes**
- `agy plugin validate --strict $HOME/.gemini/config/plugins/aletheia-research`: **`PASS`** (`0` errors, `0` warnings).
- `aletheia audit-check <SINGLE_PATH> --safety-scan --strict-ancestors`: **`PASS`** on all `5` edited plugin files (`--include-host-hygiene` on `.md`), full plugin directory, `kaizen_watermark.json`, `KAIZEN_CHANGELOG.md`, and `scratch/KAIZEN_SCAN_60_REPORT.md`.

---

## 4. Alternative Options (B / C) & Active Status
- **Option B (Pre-Execution `python3 -c` Line-Continuation Guard Hook):** Add a deterministic `PreToolUse` check in `hooks/hygiene_core.py` rejecting `\"` inside single-quoted `python3 -c '...'` / `bash -c '...'` calls across all worker roles (closing the remaining `12` `SyntaxError`s seen on `scout-p374-halo` & `corpus-p107`).
- **Option C (Per-Stage Checkpointed `--run-live-gpu` + 4D Batch Mock in `probe.md`):** Require multi-model GPU verification scripts (`arm3e_verify.py`-class) to accept `--stage <name>` resume and test batched variable-length 4D states inside `--torch-selftest`, alongside tightening `AGENTS.md` below `23,500 B` (`93 B` margin currently).
- **Zero-Wait Active Status:** `ACTIVE` — `SOP-21 / CS-30` Cycle #59 (`Scan #60`) complete, verified, watermark advanced (`scan_count=60`, `board_seq=5807`, `transcript_line=36315`, `217` audits pinned), and logged.

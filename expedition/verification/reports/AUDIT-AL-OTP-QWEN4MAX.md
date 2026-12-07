# AUDIT-AL-OTP-QWEN4MAX — Independent Cross-Family Verification of `Foundation-0/aletheia` Airlock & OTP Supervision PR (`#1`)

- **Report ID:** `AUDIT-AL-OTP-QWEN4MAX`
- **Date:** 2026-11-25
- **Target:** `publish/aletheia-rescue-supervision-airlock/` (`feat/aletheia-v21-law1b-airlock-otp @ ad9f2d3b4882…e49` atop `origin/main @ 9620626922…f06`, compared against staging source `publish/aletheia-v21-proposals/`)
- **External Collaborator Provenance:** Alibaba Qwen4-Max (`qwen4-max`, Qwen Code CLI `qwen 0.28.4`, strict read-only `--approval-mode yolo --exclude-tools edit write_file enter_worktree agent save_memory manage_memory`, `--advisor off` on follow-up #2, CPU-only, zero-model-pollution clean-room prompts per `SOP-11`), supplemented with deterministic PR-file `audit-check` & `diff -u` verification on the 4 PR-added files.
- **Verdict:** **`VERIFIED_WITH_NITS`** (`0` PR-introducing blockers; merge-ready alongside `cave-expedition#1`) — `git status --porcelain` empty pre/post, `DCO=1`, `REV_LIST=0 1`, `4` strictly additive files (`+2356/−0`), both `.py` modules byte-identical to staging, both `spec/proposals/*.md` deltas confirmed to strictly strip unmerged off-PR `AUDIT-105R`/`110R`/`111R` citations, `git merge-tree RC=0` (`0` overlap across `<=30` refs), `test_supervision_airlock_r5.py` `OK ×3 -I`, `tests/run_all.py` `RC=0 ×3 -I`, `twin-check --cave-root publish/cave-s20c-physical-telemetry` `RC=0` (`OK=7, DRIFT=0, PENDING=2`), R4 scripts `3/3 PASS`, and `4/4` PR-added files pass `aletheia audit-check --strict-ancestors --safety-scan` with `safety=0, leaks=0, crlf=0` (whole-repo `safety-scan` flags `48` pre-existing findings strictly in `8` untouched `origin/main` files).

---

## 1. Git Integrity & Staging Parity — `PASS`

| Check | Result | Receipt |
|---|---|---|
| `git status --porcelain` pre/post | Empty (`0` dirty, `0` `__pycache__`, `0` `/tmp` left) | Clean working tree across all runs |
| Commit / ancestry | `ad9f2d3b4882…e49` atop `origin/main @ 9620626922…f06` | `rev-list --left-right --count` = `0 1` |
| DCO | `1` (`Signed-off-by: shahid arifuddin`) | Commit trailer verified |
| Diff shape | **`4` files, `+2356/−0`** (additive only) | `aletheia/supervision_airlock.py` (`1333`), `tests/test_supervision_airlock_r5.py` (`878`), `spec/proposals/TWO_ZONE_AIRLOCK_AND_OTP_SUPERVISION.md` (`81`), `spec/proposals/SERENDIPITY_AND_UNMERGED_PR_MINING.md` (`64`) |
| `.py` parity vs `publish/aletheia-v21-proposals/` | **Byte-identical** (`2/2` `.py` files) | `cmp` exit `0` |
| Spec deltas vs `publish/aletheia-v21-proposals/` | `TWO_ZONE…md` (`4+/4−`), `SERENDIPITY…md` (`2+/2−`) | `diff -u` confirms sole change is stripping off-PR `AUDIT-105R` / `AUDIT-110R` / `AUDIT-111R` ID citations; `0` functional hunks |
| `git merge-tree --write-tree HEAD origin/main` | **`RC=0`** (tree `eef97aac…`), `0` path overlap (`<=30` refs, `0` pull refs) | Conflict-free |

---

## 2. Two-Zone Airlock, `ClaimLedger`, & OTP Architecture Audit — `PASS`

- **Two-Zone Blinding Boundary (`aletheia/supervision_airlock.py:435,453`):** `strip_zone_a_to_airlock_envelope` whitelists and deep-copies strictly the 4 blinded fields (`test_03` confirms deep-copy isolation); `validate_airlock_envelope` enforces closed keysets, recursive leak-key scanning (`strip().lower()`), non-str-key/float/complex rejection, `>=2` case-distinct outcome grammar, `novelty_default=N0`, unique pinned IDs/seeds, and `..` / absolute-path refusal.
- **ClaimLedger Binding (`:588,692,709,726,732,753,756`):** `certify_two_zone_airlock` recomputes `envelope_sha256` (refusing mismatches), requires outcome grammar membership, caps Part-I at `linguistic_ceiling`, enforces `r5_killed/r5_total`, and demands null counterexample for `VERIFIED` vs minimal counterexample on adverse verdicts.
- **OTP Restart Intensity & Isolation (`:975,1011,1016,1149`, tests `:731-741`):** `certify_restart_intensity_trace` rejects `bool` for `max_restarts >= 0`, checks rational `window > 0` (`ERR_ZERO_WINDOW`), applies inclusive `now - window` sliding bounds, escalates strictly at `len(active) > max_restarts` (faithful `supervisor.erl` semantics, tested on rational `1/3` window escalating at `1/1`), verifies `monitor`/`link_untrapped`/`link_trap_exit` including untrappable `kill`, and terminates `decide_hybrid_supervision` on `retry_budget_exhausted`.
- **Tamper-Resistance & Isolation (`:1159,1171`, tests `:862-867`):** `mock.patch.object` tests verify certifier tampering (`ERR_COORDINATOR_COLLATERAL_KILL`, `OTHER`), CLI exit `1`, and in-suite 3-mode `-I` subprocess `--json` parity.

---

## 3. Isolated Suites, `twin-check`, `audit-check`, & Hygiene — `PASS` (PR Scope)

| Gate | Result | Notes |
|---|---|---|
| `test_supervision_airlock_r5.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`OK ×3`** (`rc=0`) | Zero bare `assert`s (`-O` parity) |
| `tests/run_all.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`rc=0 ×3`** | Full regression suite clean |
| `twin-check` (pre-`#1` `publish/cave-expedition/`) | `rc=1, status=DRIFT` (`OK=4, DRIFT=5`) | All 5 drifts on `cave` side (`AUDIT-101`, `N2` heading, `frontier_seams`, `LICENSE`, CI); `aletheia.cites_known_audits OK` |
| `twin-check --cave-root publish/cave-s20c-physical-telemetry` | **`rc=0, status=PENDING`** (`OK=7, DRIFT=0, PENDING=2, SKIP=0`) | `aletheia.cites_known_audits` & `cave.n2_set_matches` (`AUDIT-020R`) declared & tracked to `cave-expedition#1` |
| `audit-check . --strict-ancestors --safety-scan --scripts …` | `380` files (`142 .py`, `50 .json`), R4 **`3/3 PASS`**, `CRLF=0, leaks=0, bare_assert=0, syntax=0, pycache=0, ancestors=0`; `safety-scan` `48` findings (`rc=1`) | **All `48` `safety-scan` findings live strictly in `8` pre-existing `origin/main` files** (`CHANGELOG.md`, `adapters/*`, `prompts/*`, `spec/LAWS_AND_GATES.md`, `tests/test_safety_r5.py`) |
| `audit-check <file> --strict-ancestors --safety-scan` on all `4/4` PR files | **`4/4 PASS`** (`passed=True, safety=0, leaks=0, crlf=0`) | Zero findings introduced by PR |

---

## 4. Non-Blocking Nits (`0` PR Defects)

1. **Repo-wide `safety-scan` baseline (`origin/main`):** The `48` `agent safety-surface findings` (`5` undecodable) originate exclusively from `8` untouched `origin/main` files; all `4/4` PR files score `0` findings.
2. **Contract `PENDING=2` items:** Both `twin-check` pending declarations resolve automatically when `Foundation-0/cave-expedition#1` merges.
3. **Environmental `-I` invocation note:** `python3 -I -B -m aletheia ...` fails on uninstalled source checkouts because `-I` strips `cwd`; CLI gates (`twin-check`, `audit-check`) must be invoked with `python3 -B -m aletheia ...` (matching `AGENTS.md`).
4. **Declared airlock boundary:** Blinding checks keys (normalized `strip().lower()`) rather than semantic free-text smuggling or live filesystem re-hashing, matching the module docstring's explicit scope declaration.

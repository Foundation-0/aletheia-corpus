# AUDIT-EXPQ17-SHELL-EXT: `aletheia-shell` (`EXP-Q17` Display Guard, Bridge Plugin & `aletheia-deck`) External-CLI Audit

- **Audit ID:** `AUDIT-EXPQ17-SHELL-EXT` (`#3043`)
- **Date (UTC):** `2026-11-25`
- **Target:** `publish/aletheia-shell-s52-display-guard` (`Foundation-0/aletheia-shell`, `isPrivate=false`), branch `feat/exp-q17-screen-sleep-and-aletheia-deck` @ `6d872e99e4c65fecfc9c10c0639179aa8d422cd2` (`36` changed files, `+4719 / -62` vs `404667b`)
- **Provenance:** `claude 2.1.332` (`-p --strict-mcp-config --add-dir /tmp --tools "Read,Grep,Glob,Bash" --allowedTools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit" --permission-mode dontAsk --permission-prompts none --effort medium --max-turns 35`), strictly read-only on repository (`git status --short` clean pre/post; C++/Qt6 build & offscreen tests executed inside a self-cleaned `/tmp` copy), CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`), `SOP-11` zero-model-pollution prompt.
- **Final Verdict:** **`NEEDS_FIX`** (`2` verified defects `D1`, `D2` blocking push; `11` nits `N1–N11`; static/git/Python/Qt6 gates clean)

---

## Verdict
**NEEDS_FIX**

## Executive Summary
Most of the branch is in good shape:
- **Repo hygiene:** `HEAD` is `6d872e99`, the tree is clean before and after, both commits carry a sign-off (DCO), and it merges cleanly into both target branches. There are no `/home/` paths, secrets, `__pycache__` files or bare `assert` statements.
- **Tests:** all 3 Python suites pass in all 3 isolated modes (9/9 runs). The Qt build and its offscreen tests pass 9/9 in a throwaway `/tmp` copy, which was then deleted.
- **Security:** every dynamic QML text uses plain text. Commands are passed as argument lists, never through a shell, and every state write goes through a temp file plus an atomic swap.

There is one substantive defect, which I reproduced:
- **D1:** a single inbox line longer than 8 KiB stops the inbox hook for good. That message and every later one are never delivered to the Coordinator.

There is also a smaller one:
- **D2:** the thermal guard can make an already-dim OLED brighter, which breaks a rule its own docs state.

## Git, Hygiene, Merge & Static Gate Verification
| Gate | Result |
|---|---|
| `git rev-parse HEAD` | `6d872e99e4c65fecfc9c10c0639179aa8d422cd2` on `feat/exp-q17-screen-sleep-and-aletheia-deck` (PASS) |
| `git status --short` pre / post / after every batch | 0 / 0 / 0 (PASS) |
| DCO | `DCO=1` (`Signed-off-by:` on `6d872e9` and `404667b`) (PASS) |
| `merge-tree --write-tree` vs `origin/feat/aletheion-display-and-thermal-guard` | `RC=0`, 0 conflicts (HEAD is 1 commit ahead, 0 behind) (PASS) |
| `merge-tree --write-tree` vs `origin/main` | `RC=0`, 0 conflicts (2 ahead, 0 behind) (PASS) |
| Diff `404667b..HEAD` | 36 files, +4719 / −62 (PASS, matches the scope) |
| `__pycache__` / `*.pyc` (working tree + tracked) | 0 / 0 (PASS) |
| `HOME_LEAKS` (`/home/` in tracked files) | 0 (PASS) |
| Secret/token patterns (`ghp_`, `github_pat_`, `sk-`, `AKIA`, private keys, `xox`) and personal identifiers | 0 (PASS) |
| Bare `assert` (Python AST, all 10 tracked `.py` files) | 0 (PASS) |
| Tracked changes under `usr/share/omarchy` | 0 (PASS) |
| System `/usr/share/omarchy` (`pacman -Qkk omarchy`, read-only) | 2329 files, 1 altered (`install/helpers/logging.sh`, mtime 2026-11-04). This is older than both commits, so it is **not caused by this repo**. 0 files under `/usr/share/omarchy` are newer than `404667b`. (PASS) |

## Python (`-I ×3`) & C++/Qt6 Offscreen Test Results
| Suite | `-I -B` | `-I -O -B` | `-I -B -W error` |
|---|---|---|---|
| `tests/test_aletheion_display_thermal_guard_r5.py` | 4 OK | 4 OK | 4 OK |
| `tests/test_aletheia_shell_r5.py` | 6 OK | 6 OK | 6 OK |
| `antigravity-plugins/aletheia-deck-bridge/tests/test_deck_bridge.py` | 6 OK | 6 OK | 6 OK |

- Every run returned RC=0 with 0 skips and 0 failures.
- `-I` needs no extra import path setup. The tests find their own folder from `__file__` (`ROOT/"bin"` and `PLUGIN_ROOT/"scripts"`) and add it to `sys.path` themselves.
- **Qt6:**
  - Built in an isolated temp dir under `/tmp/` (removed afterwards, 0 left over) with `qmake6` + `make`. `aletheia-deck` built with no warnings or errors, and so did `aletheia-deck_tests`.
  - `QT_QPA_PLATFORM=offscreen QT_FORCE_STDERR_LOGGING=1 ./aletheia-deck_tests` reported **`Totals: 9 passed, 0 failed, 0 skipped, 0 blacklisted`**, RC=0.
  - `HOME` and `XDG_RUNTIME_DIR` pointed inside the temp directory, so nothing touched user config.

## Deep Security & Code Review Findings

### Confirmed clean
- **QML text:**
  - There are no `RichText`, `StyledText`, `AutoText` or `MarkdownText` settings, and no `eval`, `createQmlObject` or `openUrlExternally` calls. No QML file uses a raw `Text{}`.
  - All 35 dynamic labels go through `PlainLabel` (`apps/aletheia-deck/src/PlainLabel.qml:6` forces `Text.PlainText`). All 3 editable `TextArea`s set `TextEdit.PlainText` (`Main.qml:927,950,973`).
  - `BarWidget.qml` only ever runs fixed command strings and strips `<>` from tooltips.
- **Running processes:**
  - `QProcess::startDetached` is given an argument list (`backend.cpp:673,681`).
  - The Python helpers call `subprocess.run` with lists, with no `shell=True` and with timeouts.
  - Brightness values are cast to int and clamped (`aletheion_display.py:379,424`).
  - The Hyprland window address is checked against `^0x[0-9a-fA-F]+$` before use (`aletheion_display.py:666`).
- **Atomic writes:**
  - The deck uses `QSaveFile` (`backend.cpp:477-498`).
  - The guard state files use a temp file opened with `O_EXCL|O_NOFOLLOW`, then `fsync`, then `os.replace` relative to the directory, then an `fsync` of the directory. They also refuse symlinks and hardlinks (`aletheion_therm_display_guard.py:435-482`, `aletheion_display.py:214-229`).
- **Hooks fail open:**
  - Both hooks print `{}` on any exception, bad JSON or empty input (`pre_invocation_inbox.py:355-369`, `post_tool_sync_deck.py:490-502`).
  - All reads are size-capped. The only external-state subprocess is a `mlos gpu-lease --status` call with `CUDA_VISIBLE_DEVICES=""`; there are no sqlite or other internal database reads.
- **Thermal and wake logic:**
  - Dimming uses `min(cur_pct, 35)` before floor clamping (`aletheion_therm_display_guard.py:98`, see D2).
  - The socket2 watcher blocks on `recv` with a 5 s timeout and reconnects, and it only reacts to `dpms`/`dpmsv2` "on" events for `eDP-1` or `DP-3` (`:101-118, :534-583`).
- **Workers and echoes:** the inbox hook returns `{}` for worker transcripts (`pre_invocation_inbox.py:286`), and the Coordinator's own `edit_file`/`write_file` updates the stored hash so it doesn't echo back.

### Defects
- **D1 — An inbox line longer than 8 KiB stops message delivery permanently.**
  - **Cause:** `pre_invocation_inbox.py:222-228` reads with `fh.readline(8192)`. A longer line comes back as 8192 bytes with no newline. The code treats that as a line still being written, resets `new_offset = line_start` and stops. The saved position never moves past it.
  - **Why it can happen:** the deck writes inbox lines with no length limit (`apps/aletheia-deck/src/backend.cpp:585-603`). The message box has no `maximumLength`, so Qt's default of 32767 characters applies (`Main.qml:1011`, `:632`, `:794`). A large paste is enough to trigger it.
  - **Reproduced in `/tmp`:** one 9000-character entry followed by a short one gave `injected=False, offset=None` on 3 turns in a row. The second message was never delivered.
  - **Fix:**
    - Treat a capped read with no newline as a complete oversized line when more data follows it, or skip ahead to the next `\n` and emit a truncated notice so offset advances cleanly.
    - Limit text length in `sendToCoordinator` and set `maximumLength` on the input fields.
    - Add a regression test.
- **D2 — The thermal shed can make a dim OLED brighter, against its own documented rule.**
  - **The rule:** `"NEVER brightens an already-dim OLED"` (`bin/aletheion_therm_display_guard.py:11,91`).
  - **What happens:** `compute_shed_target_pct` clamps to a floor of `MIN_BRIGHTNESS_FLOOR_PCT=20` (`:60, :81-98`). Measured: `5 -> 20`, `10 -> 20`.
  - **Compounding issue:** `read_intel_backlight_pct` applies the same floor before saving (`:364`). So `saved_brightness_pct` records `20` instead of the real `5`, and restore also lands on `20%`.
  - **Fix:** use `min(actual_pct, shed_pct)` and only apply the floor when actually lowering brightness (`cur_pct > shed_pct`), storing the true un-clamped current percentage on read.

### Nits
- **N1 — Echo suppression can swallow a real PI edit.**
  - `post_tool_sync_deck.py:388-402` overwrites the stored hash every time without checking it. If the PI edits `SHARED_WORKSPACE.md` between the last `PreInvocation` and the Coordinator's own edit, the PI's change is never announced. The `PostToolUse` hook also doesn't check who is calling, so a worker's edit to that file suppresses the notice too.
- **N2 — Shared state files are read, changed and written back with no lock.**
  - `bridge_state.json` is written by both hooks (`pre_invocation_inbox.py:168-175`, `post_tool_sync_deck.py:398-401`). The guard state file is written similarly by the daemon loop, socket2 thread, and CLI (`aletheion_therm_display_guard.py:501/520, 595/610`, `aletheion_display.py:564/582`), leaving a small window for lost concurrent field updates.
- **N3 — The plugin's atomic write is weaker than the guard's.** `_atomic_write_text` doesn't `fsync` the directory and leaves the temp file behind if `os.replace` fails (`post_tool_sync_deck.py:83-85`, `pre_invocation_inbox.py:88-90`).
- **N4 — `focus-deck` launches the deck through a shell.**
  - `hl.exec_cmd("…")` gets a binary path from `PATH` / `HOME` escaped for Lua (`\`, `"`) but not for `/bin/sh` (`aletheion_display.py:693-694`), plus a local fallback (`Work/aletheia-deck/build/...` at `:685`).
- **N5 — Launch failures are silent.** The return value of `startDetached` is ignored (`backend.cpp:673,681`), and the "not found" banner shows an empty path when the binary can't be resolved (`:670,678`).
- **N6 — The whole inbox is re-read constantly.** `reloadInboxAndAck` reads all of `PI_INBOX.jsonl` on every 1.5 s poll and every watcher event, and the watcher is re-armed each time (`backend.cpp:75-77,101-106,550-552`).
- **N7 — Saving the workspace has a small race.** `saveWorkspaceNow` re-reads, merges, then writes (`backend.cpp:505-522`), so a concurrent Coordinator write inside that window is lost.
- **N8 — Inbox text can fake extra lines in the system message.** `sanitize_untrusted_text` keeps `\n` (`pre_invocation_inbox.py:33,54-63`), allowing multiline text to visually mimic `- [kind] (id=…)` items inside `systemMessage`.
- **N9 — Worker detection is fragile.** Relies on one literal sentence in the first 8 KiB of transcript (`pre_invocation_inbox.py:123`), and wipes the role cache past 64 entries (`:131`).
- **N10 — Window rule keys only partly verified.** `configs/omarchy-4.5-aletheia-deck-window-rule.lua:3-7` uses `monitor` and `tile`; only `o.window(...)` and `workspace =` appear in shipped Omarchy examples (no runtime window-rule unit test).
- **N11 — Screen-sleep wake-up needs the guard daemon.** Only the daemon's socket2 watcher restores ScreenPad backlight on wake (`aletheion_display.py:557,585`); docs do not call out that ScreenPad stays at `0` if the daemon is stopped.

## Verification Ledger
| # | Check | Evidence | Status |
|---|---|---|---|
| 1 | HEAD / branch | `6d872e99…` | PASS |
| 2 | Clean tree before, during and after | `git status --short` = 0 ×4 | PASS |
| 3 | DCO | `Signed-off-by:` present | PASS |
| 4 | Merge into both targets | RC=0, 0 CONFLICT ×2 | PASS |
| 5 | pycache / HOME / secrets / bare-assert | 0 / 0 / 0 / 0 (AST, 10 files) | PASS |
| 6 | `/usr/share/omarchy` untouched | 0 repo changes; 0 files newer than `404667b`; 1 older altered file | PASS |
| 7 | Python 3 suites × 3 modes | 9/9 RC=0, 16 tests per mode, 0 skips | PASS |
| 8 | Qt build + offscreen tests | 9 passed / 0 failed / 0 skipped | PASS |
| 9 | `/tmp` left clean | `aletheia_deck_audit_*` = 0 (scratch cleaned) | PASS |
| 10 | QML plain text everywhere | 35 `PlainLabel` + 3 `PlainText` `TextArea`s, 0 risky text formats | PASS |
| 11 | Commands are argument lists, no shell injection | all list-based; one shell launch noted (N4) | PASS (N4) |
| 12 | Atomic writes | `QSaveFile` and temp-file + `os.replace` everywhere | PASS (N3) |
| 13 | Hooks fail open with `{}` | both hooks | PASS |
| 14 | Inbox keeps delivering on long lines | **stops permanently** (reproduced) | FAIL (D1) |
| 15 | Thermal dimming never brightens | floor gives `5 -> 20` | FAIL (D2) |
| 16 | Worker / echo suppression | present; gaps noted | PASS (N1, N9) |
| 17 | socket2 wake watcher | blocking with timeout, reconnects | PASS (N11) |
| 18 | Lua window rule | `workspace` key confirmed; `monitor`/`tile` not confirmed | WARN (N10) |

---

## R2 Delta Verification (`2026-11-25`, `HEAD == f4bffdbdce6ffe626b68ce22ab632e98440dd8b5`, Parent `6d872e99`)

- **R2 Provenance:** `claude 2.1.332` (`-p --strict-mcp-config --add-dir /tmp --tools "Read,Grep,Glob,Bash" --allowedTools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit" --permission-mode dontAsk --permission-prompts none --effort medium --max-turns 30`), strictly read-only on repository (`git status --short` clean pre/post; C++/Qt6 build & offscreen tests in self-cleaned `/tmp` copy), CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`), `SOP-11` zero-model-pollution prompt.
- **R2 Delta Verdict:** **`VERIFIED_WITH_NITS`** (`D1`, `D2`, and hardening nits `N1–N5/N8–N9/N11` **CLOSED**; `2` low-severity non-blocking nits `R2-N1`/`R2-N2`; **ready to push**).

### R2 Delta Summary & Hygiene/Merge Gates (`10` Files Changed, `+564 / -234`)
| Gate | Result |
|---|---|
| `HEAD` | PASS: `f4bffdbdce6ffe626b68ce22ab632e98440dd8b5` |
| `git status --short` pre / during / post | PASS: empty every time |
| DCO (`Signed-off-by:` on `f4bffdbd`) | PASS: `DCO=1` |
| `__pycache__` / `*.pyc` (tracked and on disk) | PASS: `0 / 0` |
| `HOME_LEAKS` (tracked files / diff) | PASS: `0 / 0` |
| Secrets / bare `assert` (AST of `10` tracked `.py` files) | PASS: `0 / 0` |
| `merge-tree --write-tree` vs `origin/feat/aletheion-display-and-thermal-guard` & `origin/main` | PASS: `RC=0` (×2, `0` conflicts) |
| `/tmp` cleanup | PASS: `0` temp directories remaining |

### Closure Verification (`D1`, `D2`, `N1–N5`, `N8–N9`, `N11`)
- **`D1` — PASS (`>8 KiB` Inbox Line Stall Closed):**
  - `antigravity-plugins/aletheia-deck-bridge/scripts/pre_invocation_inbox.py:30` sets `MAX_LINE_BYTES = 8192`; `:303-336` scans forward in 8 KiB chunks (up to 1 MiB) past `\n`, advances offset cleanly, and emits a bounded notice via `_extract_oversized_item` (`:245`, ending `[oversized inbox line … truncated]`), while short incomplete trailing lines still wait cleanly.
  - **Live reproduction PASS:** `10,000`-char entry followed by normal message delivered BOTH entries, capped longest line at `1,822` chars, and advanced offset to EOF (`{}` next turn); partial `9,000`-byte trailing write waited until newline and then delivered both cleanly.
  - **Input Caps & Regression Tests:** `apps/aletheia-deck/src/backend.cpp:590-592` (`1,800` chars), `apps/aletheia-deck/src/Main.qml:636,799,1017` (`maximumLength: 1800`), `test_deck_bridge.py:268` (`test_07`, `10,000` chars), `aletheia-deck_tests.cpp:146-149`.
- **`D2` — PASS (`<20%` OLED Brightening Closed):**
  - `bin/aletheion_therm_display_guard.py:373-379`: `read_intel_backlight_pct()` returns unclamped `0–100` (`50/1000 -> 5`); `:92-111`: `compute_shed_target_pct` leaves `cur_pct <= shed_pct` untouched (`0->0, 5->5, 10->10, 20->20, 35->35`) and clamps `MIN_BRIGHTNESS_FLOOR_PCT=20` only when lowering (`36->35, 80->35`); `:659` skips `brightnessctl` if `target >= cur_pct`; `:674` restores true saved percentage (`5%`/`10%`).
  - **Regression Tests:** `tests/test_aletheion_display_thermal_guard_r5.py:260-261,326-333`.
- **Hardening Nits Closed:**
  - `N1` PASS (`post_tool_sync_deck.py:427` skips doc-hash sync via `_is_worker_transcript` `:408`); `N9` PASS (`pre_invocation_inbox.py:146-176` 16 KiB scan + LRU cache eviction, see `R2-N2`).
  - `N2` PASS (`fcntl.flock` around read-modify-write on `bridge_state.json` at `pre_invocation_inbox.py:75,391`, `post_tool_sync_deck.py:448`, and `display_guard.json` at `aletheion_display.py:148,493,599,639,918` + `aletheion_therm_display_guard.py:400,539`, lock released before subprocess launch).
  - `N3` PASS (`_atomic_write_text` unlinks temp on `os.replace` failure + parent dir `fsync` at `pre_invocation_inbox.py:90,119`, `post_tool_sync_deck.py:107-109`).
  - `N4` PASS (`aletheion_display.py:720-731` drops local `Work/aletheia-deck/build` fallback and applies `shlex.quote` + Lua escaping).
  - `N5` PASS (`backend.cpp:679,690` checks `startDetached` return and reports empty-path fallback banner); `N8` PASS for `\r\n` (`pre_invocation_inbox.py:40,434-437`, see `R2-N1`); `N11` PASS (`apps/aletheia-deck/README.md:29-31` documents guard daemon wake + `wake-restore`).

### R2 Re-Run Test Results (`-I ×3` Python + Isolated Qt6 Offscreen)
- `tests/test_aletheion_display_thermal_guard_r5.py`: **`4/4 OK ×3`** (`-I -B`, `-I -O -B`, `-I -B -W error`, `RC=0`)
- `tests/test_aletheia_shell_r5.py`: **`6/6 OK ×3`** (`RC=0`)
- `antigravity-plugins/aletheia-deck-bridge/tests/test_deck_bridge.py`: **`7/7 OK ×3`** (`RC=0`)
- **Total Python:** **`17/17 OK ×3`** (`0` failures, `0` skips)
- **Qt6 (`qmake6` + `make` + `QT_QPA_PLATFORM=offscreen ./aletheia-deck_tests` in `/tmp`):** `0` compiler warnings, **`9 passed, 0 failed, 0 skipped, 0 blacklisted`**, `RC=0`.

### Remaining Non-Blocking Low-Severity Nits
- **`R2-N1` (low):** `_WS_LINE_RE` (`pre_invocation_inbox.py:40`) folds `\r`/`\n` but not Unicode line breaks (`\u0085`, `\u2028`, `\u2029`), which `str.splitlines()` treats as breaks.
- **`R2-N2` (low):** Worker detection (`pre_invocation_inbox.py:164`, `post_tool_sync_deck.py:419`) matches literal `<swarm_worker>` inside the first 16 KiB prior to `USER_INPUT` check.
- **`R2-N3` / `R2-N4` (info):** Lines `>1 MiB` split across chunks (no stall); restoring a `0%`-saved OLED returns to `0%`. Zero regressions found.

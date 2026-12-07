# Clean-Room Verification Report: `AUDIT-AL-SAFETY-R3`

- **Audit ID:** `AUDIT-AL-SAFETY-R3`
- **Timestamp:** `2026-11-24 06:31`
- **Auditor:** `verifier` (independent zero-shared-code clean-room audit)
- **Target:** `Foundation-0/aletheia#35` R3 FF candidate at `publish/aletheia-fix-safety-evasions/` (`branch: fix/issue13-safety-evasions-and-bounds`, `HEAD: 2ec357255206606df3f3ddaf7ceae089d0ada7a7`, `PARENT: c5a5513be43180b909f6446e200b7179dc64c67d`, `TREE: f8bc9e5470b148ef84f2910bcae46ce88095dfc4`) + reply draft `symbiosis/stream/reviews/ALETHEIA_PR35_R2_REPLY.md`
- **Oracle Class:** `exact` + `anchor`
- **Novelty Tag:** `N1`
- **Verdict:** **`PARTIAL/FRAGILE`**

> **Summary Verdict:** All `6/6` `@orda-aska` review items (`MF#1`–`MF#6`) and Optional Nit `#2` are verified **CLOSED** on `2ec35725`, with `14/14` `git merge-tree --write-tree RC=0` vs fresh `origin/main` (`e750006f`, post-`#44/#46/#51`) and PRs `#31/#32/#34/#35/#38/#44–#51`, 4-mode + `-X int_max_str_digits=0` parity `100%` passing (`3/3`, `7/7`, `105/105` OK), `29/29` (`100.0%`) live `aletheia mutate`, `150/150` (`100.0%`) diff-line AST `BoolOp`, and `audit-check PASS`. **HOWEVER**, clean-room adversarial auditing caught **`1` HIGH + `1` MED + `2` LOW** concrete defects (`AL-PR35-VER-01..04`) — led by a live catastrophic $O(2^N)/O(3^N)$ **YAML `args:` ReDoS hang** (`>10 min` on 40 benign YAML items, `1.59 s` on 20 items, triggered even WITHOUT `npx`/`bunx`!) inside `_YAML_ARGS_YES_LIST_RE` / `_STRUCTURED_NPX_YES_*_RE` (`aletheia/safety.py:70-91`, modified by PR `#35`). A crisp ~20-line R4 FF commit + reply refresh clears PR `#35` cleanly for immediate push.

---

## 1. Git State, Strict 2-File Manifest, Hygiene, Merge-Tree, & `audit-check`

| Artifact | Lines / Bytes | Exact SHA-256 | Static Hygiene |
| --- | --- | --- | --- |
| `aletheia/safety.py` | `1,407` L / `52,027` B | `f10338314fef4462ac6a40447575f780563d2652b66117cd54e7db87d55441e3` | `0` bare asserts, `0` AST floats/`float()`, `0` `.isdigit()`, `0` `secret*` vars, `0` `islink`, `0` CRLF, `0` leaks, `0` off-PR tags |
| `tests/test_safety_evasions_r5.py` | `816` L / `45,085` B | `371c42d3b84fd7885b6fec9dad461e11b1f391dbdb6ced0f44cd81ee284a54d2` | `0` bare asserts, `0` `secret*` vars, `0` `/dev/null` writes (read-only stat test at `L637`), `0` CRLF, `0` leaks, `0` off-PR tags |
| `symbiosis/stream/reviews/ALETHEIA_PR35_R2_REPLY.md` | `27` L / `7,231` B | `7566b7004f854316f2b96e4233301f593dda7a727fcf022acdbd03ee18d0f440` | `0` CRLF, `0` leaks, `0` off-PR tags (see `AL-PR35-VER-04` for post-migration citation refresh) |

- **Git Pinning & Scope:** `HEAD=2ec357255206606df3f3ddaf7ceae089d0ada7a7`, `PARENT=c5a5513be43180b909f6446e200b7179dc64c67d`, `TREE=f8bc9e5470b148ef84f2910bcae46ce88095dfc4`, `DCO=2/2` (`Signed-off-by:` on both `2ec35725` and `c5a5513b`), `DIRTY=0`, `SRC_PYC=0`. Diff vs freshly fetched `origin/main` (`e750006f6bd81f61718eb6195c7ef788f857fef8`) is strictly `2` files (`M aletheia/safety.py`, `A tests/test_safety_evasions_r5.py`); zero touches to `audit_check.py`, `cli.py`, or `.github/workflows/`.
- **Read-Only `git merge-tree --write-tree` Matrix (`14/14 RC=0`):**
  - Fresh `origin/main` (`e750006f`, post-`#44/#46/#51`): **`RC=0`**
  - Open/recent PR heads `#31 (86373326)`, `#32 (8b1e49c1)`, `#34 (b1d69d78)`, `#35 (c5a5513b)`, `#38 (41b631ae)`, `#44 (0761d490)`, `#45 (923fd797)`, `#46 (f0a0d953)`, `#47 (537d877f)`, `#48 (c48433b3)`, `#49 (ae37d82e)`, `#50 (b301b5e9)`, `#51 (8b8bf3ab)`: ALL **`RC=0`**.
- **`aletheia audit-check`:**
  - Full repo (`aletheia-v2` & repo `aletheia.cli`): **`PASS`** (`failures=0`, `findings=0`).
  - Isolated 2-file PR surface (`--strict-ancestors --safety-scan`, `aletheia-v2` & repo `aletheia.cli`): **`PASS`** (`failures=0`, `findings=0`, `safety_clean=True`).

---

## 2. Verification of All `6/6` `@orda-aska` Must-Fix Closures + Nit `#2`

| Item | Status | Clean-Room Adversarial Receipts |
| --- | --- | --- |
| **MF#1** (`xargs`/`sudo`/`env`/wrapper ReDoS) | **CLOSED** *(see `AL-PR35-VER-01` for YAML ReDoS)* | Linear $O(n)$ walkers verified: `xargs` `-a`*100 (`0.28 ms`), `-`*200 + delete (`0.22 ms`, flagged), `-I X `*100 (`0.61 ms`); `sudo -u `*100 (`0.34 ms`); `env -u `*100 (`0.33 ms`); `env FOO=bar `*400 (`3.36 ms`); nested quotes (`0.78–0.90 ms`); `bash`/`set`/`find -exec` 50–200 reps (`0.21–0.55 ms`); linear scaling `t50 -> t400`: `xargs 0.17 -> 0.65 ms`, `sudo 0.20 -> 1.26 ms`, `env 0.45 -> 3.41 ms`. |
| **MF#2** (Quoted subcommands) | **CLOSED** | All `4/4` review repros (YAML `run:`, `package.json`, `ssh` single/double quote, Dockerfile `RUN ["/bin/sh", "-c", ...]`) + escaped JSON quotes flagged (`unguarded_rm_rf_variable`). All `6/6` `bash -cu` / `sh -eu -c` / `set -u` / `set -o nounset` controls clean (`0` FP). Scanning `tests/test_safety_r5.py` restores exact **`53` findings**. *(Non-blocking note: Dockerfile JSON exec-form `["/bin/bash", "-cu", ...]` splits `-cu` across JSON tokens so remains conservatively flagged, while `["/bin/bash", "-c", "set -u; ..."]` is clean.)* |
| **MF#3** (`os.lstat` before `os.open` + `(st_dev, st_ino)`) | **CLOSED** | Live blocked FIFO writer subprocess stayed blocked (`writer.poll() is None`, `0` `BrokenPipeError`) under both direct scan (`0.1 ms`) and directory walk (`0.2 ms`, `skipped=non_regular_file`). Unix domain socket rejected (`non_regular_file`). Mocked `st_ino` and `st_dev` swaps both rejected (`path_changed_during_open`). |
| **MF#4** (In-tree file symlinks & `--allow-symlinks`) | **CLOSED** | In-root `CLAUDE.md -> AGENTS.md` scans clean (`clean=True, files_scanned=2, skipped_files=[]`); chained in-root symlink scans `3` files clean; live `aletheia.cli audit-check <dir> --safety-scan --allow-symlinks` exits `0` (`passed=True`); in-root symlink to hazardous script reports findings on both (`finding_count=2`). Direct symlink, out-of-root symlink, sibling prefix-confusion (`mf4_pre` vs `mf4_pre_evil`), broken symlink, symlink loop, directory symlink (`symlink_directory_not_followed`), in-root symlink to live blocked FIFO (`blocked=True, 0.3 ms, 0 BrokenPipeError`), symlink to Unix socket, and symlink to oversized file all fail closed. |
| **MF#5** (`find -exec` wrappers) | **CLOSED** *(see `AL-PR35-VER-02` for `stop_tokens` edge)* | All `20/20` wrapper tests (`env`, `sudo`, `command`, `nice`, `timeout`, `stdbuf`, `nohup`, `builtin`, `time`, `exec`, `xargs`, chained `env -i sudo -u root nice -n 5 timeout 10 ...` with `+` and `\;`) detected (`find_exec_rm`). All `4/4` review negative controls (`command FOO=1`, `timeout \;`, `sudo -`, `env FOO=1 echo`) clean. |
| **MF#6** (`CYA-GAP-03` docstring) | **CLOSED** | Module docstring (`aletheia/safety.py:10-16`) cleanly separates `(a)` guarded variable delete checks from `(b)` unconditional dynamic-execution & deletion-wrapper checks. |
| **Nit #2** (`MAX_JSON_NUMBER_CHARS=4300`) | **CLOSED** | Verified under `python3 -B -X int_max_str_digits=0`: `4300`-char positive int, negative int, and float PASS; `4301`-char positive int, negative int, and float FAIL (`json_parse_limit_exceeded`); `1e1000000` and `-1e1000000` PASS safely without `float()` overflow. |

---

## 3. Parity, Live `aletheia mutate`, & Diff-Line AST Mutation Sweep

- **4-Mode Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`) + `-X int_max_str_digits=0`:**
  - `tests/test_safety_r5.py`: **`3/3 OK` ×5**
  - `tests/test_safety_evasions_r5.py`: **`7/7 OK` ×5**
  - `tests/run_all.py`: **`105/105 OK` ×4** (`mutation_self_check_r5: 13/13 = 100.0%`, `self_audit_r1_r4: al_pkg=True/0, tests=True/0`)
- **Live `aletheia mutate` (`aletheia/safety.py`, `--max-mutants 0 --work-root . --add-cwd --timeout 20`):**
  - **`29/29` (`100.0%`, `survived=0`, `truncated=False`, `verdict=PASS`)**.
- **Exhaustive Diff-Line AST Mutation (`945` diff lines vs `origin/main`):**
  - `BoolOp` (`46` nodes, `OP_SWAP + SUBCOND_DEL`): **`150/150` (`100.0%`, `survived=0`)**.
  - `Compare` (including chained comparison operators): **`213/214` (`99.5%`, `1` survivor — see `AL-PR35-VER-03`)**.

---

## 4. `4` Concrete Defects Requiring Crisp R4 FF (`AL-PR35-VER-01..04`)

### 1. `AL-PR35-VER-01` [HIGH] — Live Catastrophic $O(2^N)/O(3^N)$ YAML `args:` ReDoS in `_YAML_ARGS_YES_LIST_RE` / `_STRUCTURED_NPX_YES_*_RE` (`aletheia/safety.py:70-91`)
- **Provenance:** Pre-existing `_YAML_ARGS_YES_LIST_RE` from `origin/main`, **directly modified and expanded to `bunx` by PR `#35`** (`_STRUCTURED_RUNNER_VAL_RE`, `L70-91`) on a PR whose commit `2ec35725` explicitly eliminates ReDoS in `aletheia/safety.py`.
- **Root Cause:** Both `_YAML_ARGS_YES_LIST_RE` (`L71`: `r"(?:[ \t]*\n[ \t]*-[ \t]*[^\n]+)*?..."`) and the trailing list clause in `_STRUCTURED_NPX_YES_ARGS_FIRST_RE` (`L86`: `r"(?:[ \t]*\n[ \t]*-[ \t]*[^\n]+)*"`) embed `[ \t]*[^\n]+` (and adjacent `[ \t]*\n`) inside repeated quantifiers. Because `[^\n]` includes horizontal whitespace, every ordinary YAML list line (`  - foo\n`) matches in `2` ways (`" "`+`"foo"` vs `""`+`" foo"`), and lines with `2` spaces after `-` or trailing spaces match in `3+` ways — causing exponential $O(2^N)/O(3^N)$ backtracking on any benign YAML `args:` list lacking `-y`/`--yes`.
- **Live Reproducers on `2ec35725` (confirmed on `aletheia.safety.scan_text_safety_surface`):**
  - `command: npx` + `args:` + `20` × `"  - foo\n"` + `"  - bar\n"` (`167` B): **`1,593.45 ms`** (`clean=True`)
  - `command: bunx` + `args:` + `20` × `"  - foo\n"` + `"  - bar\n"` (`168` B): **`1,631.82 ms`** (`clean=True`)
  - `command: npx` + `args:` + `30` × `"  - foo\n"` + `"  - bar\n"` (`247` B): **HANG `> 2,000 ms`** (~27 min theoretical) on BOTH `_STRUCTURED_NPX_YES_CMD_FIRST_RE` and `_STRUCTURED_NPX_YES_ARGS_FIRST_RE`
  - `args:` + `30` × `"  - foo\n"` + `"  - bar\n"` (**zero `npx`/`bunx` or `command:` key at all** — hangs on ordinary Kubernetes/Docker/CI YAML!): **HANG `> 2,000 ms`** on `_STRUCTURED_NPX_YES_ARGS_FIRST_RE`
  - `args:` + `1` × auto-yes item + `25` × `"  - foo\n"` + `"other: 1\n"` (hits `L86` trailing group): **HANG `> 2,000 ms`** on `_STRUCTURED_NPX_YES_ARGS_FIRST_RE`
  - `command: npx` + `args:` + `15` × `"  -  foo\n"` (2 spaces after `-`) or `15` × `"  - foo  \n"` (trailing spaces): **HANG `> 2,000 ms`**
  - `command: npx` + `args:` + `40` × `"  - foo\n"` + `"  - bar\n"` (`340` B): **live `> 600 s` (`10+ min`) 100% CPU hang** until `SIGKILL` (`task-9414`).
- **Fix:** Replace the YAML list regex branches in `_STRUCTURED_NPX_YES_CMD_FIRST_RE` and `_STRUCTURED_NPX_YES_ARGS_FIRST_RE` with a strictly linear $O(n)$ line walker (avoiding both the $O(2^N)$ overlap and the $O(N^2)$ trailing-list backtrack against `{0,600}?` in `ARGS_FIRST`), and add `< 50 ms` regression tests in `tests/test_safety_evasions_r5.py` covering `40`–`200` benign YAML list items (`npx`, `bunx`, `args:`-only, 2-space, trailing-space, and `args:`-first).

### 2. `AL-PR35-VER-02` [MED] — `stop_tokens` Not Honored in `_skip_wrapper_flag_args` & `_skip_xargs_options` (`aletheia/safety.py:459-578`)
- **Root Cause:** `_skip_command_wrappers` receives `stop_tokens=_FIND_EXEC_END` (`{";", "\\;", "+"}`), and `timeout` (`L567`) checks `tokens[idx] not in stop_tokens`. However, `_skip_wrapper_flag_args` (`L501-502`: `if t in val_opts: idx += 2`), `_skip_xargs_options` (`L469-470`, `L476-477`), and `L532-533` do not check `stop_tokens`, allowing value-taking flags immediately before `\;` or `+` to consume the `-exec` terminator and swallow subsequent `find` predicates (`-name` is consumed as a `-...` flag!).
- **Live Reproducers on `2ec35725`:**
  - `find . -exec env -u \; <rm-cmd>` (and `sudo -u \;`, `nice -n \;`, `stdbuf -o \;`, `xargs -I \;`, `env -u +`) all report `clean=False` (`find_exec_rm`), breaking symmetry with `test_02` (`L194`: `timeout \;` -> `clean=True`).
  - Even benign `find` expressions with `-name` matching the literal filename `rm` after `\;` falsely trigger `find_exec_rm` (all four reproducers below use `-exec <wrapper> <val-flag> \; -name <literal-rm>`):
    - `env -u \;` followed by `-name` + literal `rm` -> **`clean=False` (`find_exec_rm`)**
    - `sudo -u \;` followed by `-name` + literal `rm` -> **`clean=False` (`find_exec_rm`)**
    - `xargs -I \;` followed by `-name` + literal `rm` -> **`clean=False` (`find_exec_rm`)**
    - `env -u +` followed by `-name` + literal `rm` -> **`clean=False` (`find_exec_rm`)**
    - (Compare: `timeout \;` followed by `-name` + literal `rm` -> `clean=True`.)
- **Fix:** Thread `stop_tokens` into `_skip_wrapper_flag_args`, `_skip_xargs_options`, and `L532-533`: break immediately when `t in stop_tokens`, and only advance `idx += 2` for value options when `idx + 1 < n and tokens[idx + 1] not in stop_tokens` (otherwise advance `idx += 1` and stop before `stop_tokens`).

### 3. `AL-PR35-VER-03` [LOW] — Diff-Line Chained `Compare` Boundary Survivor (`aletheia/safety.py:412`)
- **Root Cause:** In `_is_spaceless_xargs_rm_tail` (`L412`), mutating `"0" <= tail[1] <= "9"` to `"0" <= tail[1] < "9"` (`LtE -> Lt`, op index `1` of chained `ast.Compare`) survives BOTH `tests/test_safety_r5.py` and `tests/test_safety_evasions_r5.py` (`213/214` killed), because `tests/test_safety_evasions_r5.py` exercises `"-0..."` and `"-1..."` but never `"-9..."`.
- **Fix (1 line):** Add `self.assertTrue(safety._is_spaceless_xargs_rm_tail(f"-9{_RM}"))` in `tests/test_safety_evasions_r5.py:395` to reach `214/214` (`100.0%`).

### 4. `AL-PR35-VER-04` [LOW] — Stale Pre-Migration Merge-Tree & Compare Citations in `ALETHEIA_PR35_R2_REPLY.md` (`L15, L26, L27`)
- `L15` still refers to `#46` as open (`"once #34/#46 merge"`), `L27` cites pre-migration `origin/main (935299f)` and lists merged `#44, #46` as open (omitting `#49, #50, #51`), and `L26` cites `210/210 Compare` instead of chained-compare `214/214`. Refresh after the R4 FF commit citing fresh `origin/main` (`e750006f`) and the final R4 SHA.

---

## 5. Clean-Room Hygiene Receipt

- Isolated `0o700` snap `v-al-pr35-r3` deleted (`SNAP_EXISTS=NO`, `V_AL_PR35_SNAPS=0`).
- Source repository `publish/aletheia-fix-safety-evasions/` untouched (`SRC_HEAD=2ec357255206606df3f3ddaf7ceae089d0ada7a7`, `SRC_DIRTY=0`, `SRC_PYC=0`).
- Zero GitHub writes/pushes; `AUDIT_LOG.md` untouched (per `#1781`).

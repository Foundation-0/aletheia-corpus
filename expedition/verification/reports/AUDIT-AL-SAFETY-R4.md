# Clean-Room Verification Report: `AUDIT-AL-SAFETY-R4`

- **Audit ID:** `AUDIT-AL-SAFETY-R4`
- **Timestamp:** `2026-11-24 07:07`
- **Auditor:** `verifier` (independent zero-shared-code clean-room audit)
- **Target:** `Foundation-0/aletheia#35` R4 FF candidate at `publish/aletheia-fix-safety-evasions/` (`branch: fix/issue13-safety-evasions-and-bounds`, `HEAD: 0f5355bcc485db476003cedb430035d3faffd4a0`, `PARENT: 2ec357255206606df3f3ddaf7ceae089d0ada7a7`, `TREE: fccf67a2860fac6a3d2c544b03aa775167af5912`) + refreshed reply `symbiosis/stream/reviews/ALETHEIA_PR35_R2_REPLY.md` (`9f88c4a2...`)
- **Oracle Class:** `exact` + `anchor`
- **Novelty Tag:** `N1`
- **Verdict:** **`PARTIAL/FRAGILE`**

> **Summary Verdict:** All `4/4` R3 findings (`AL-PR35-VER-01..04`) and all `6/6` `@orda-aska` review items + Nit `#2` are **CLOSED**: exponential YAML ReDoS dropped from `> 600 s` to `0.90 ms` (`40` items) / `3.55 ms` (`200` items), all `14/14` `stop_tokens` negative controls pass (`clean=True`), `-9` boundary closes chained `Compare` (`253/253`), live `aletheia mutate` is `29/29` (`100.0%`), diff-line AST `BoolOp` is `177/177` (`100.0%`), 4-mode + `-X int_max_str_digits=0` parity passes `105/105 OK` ×4 (`f10d4290...`), `audit-check PASS`, and `17/17` read-only `git merge-tree --write-tree RC=0` vs fresh `origin/main` (`e750006f`) + `#31/#32/#34/#35/#38/#44–#51/#53` + local R4 `#32`/`#34`. **HOWEVER**, clean-room adversarial probing of the brand-new `_scan_structured_auto_yes_config` (`aletheia/safety.py:1044-1116`) caught **`1` HIGH + `1` MED + `1` LOW** defects (`AL-PR35-R4-01..03`): quadratic $O(n^2)$ DoS on repeated unclosed `"args: ["` (`1,622 ms` at `35 KiB`) and nested `"- args:"` (`3,052 ms` at `40 KiB`), a `-qy`/`-yq` combined short-flag YAML regression vs `origin/main` (`L1080`), and a stale `53 total` count in `ALETHEIA_PR35_R2_REPLY.md:8` (actual deduplicated count is `49`). A ~10-line R5 FF commit clears PR `#35` cleanly.

---

## 1. Git Pin, 2-File Manifest, `merge-tree` (`17/17 RC=0`), & `audit-check`

| Artifact | Lines / Bytes | Exact SHA-256 | Static Hygiene |
| --- | --- | --- | --- |
| `aletheia/safety.py` | `1,483` L / `55,034` B | `98d7233d777d33a9e2bea2d63be4b8b64c09ab19342fe3ba1395d1cb6a8b59a9` | `0` bare asserts, `0` AST floats/`float()`, `0` `.isdigit()`, `0` `secret*` vars, `0` CRLF, `0` leaks, `0` off-PR tags |
| `tests/test_safety_evasions_r5.py` | `863` L / `48,662` B | `3d61b32dd0f6f657b0d4d8c63f63c006f57843f726be5b47c59256dc3476b47e` | `0` bare asserts, `0` `secret*` vars, `0` CRLF, `0` leaks, `0` off-PR tags |
| `symbiosis/stream/reviews/ALETHEIA_PR35_R2_REPLY.md` | `29` L / `7,875` B | `9f88c4a295f102e06beed204738d73c966110f0a0b40efe78a7298f90a28343f` | `audit-check --strict-ancestors PASS`, `0` CRLF, `0` leaks, `0` off-PR tags (see `AL-PR35-R4-03`) |

- **Git Pinning:** `HEAD=0f5355bcc485db476003cedb430035d3faffd4a0`, `PARENT=2ec357255206606df3f3ddaf7ceae089d0ada7a7`, `GP=c5a5513be43180b909f6446e200b7179dc64c67d`, `TREE=fccf67a2860fac6a3d2c544b03aa775167af5912`, `DCO=3/3`, `DIRTY=0`, `SRC_PYC=0`. Strictly `2` files vs fresh `origin/main` (`e750006f`).
- **Read-Only `git merge-tree --write-tree` (`17/17 RC=0`):** Fresh `origin/main (e750006f)`, `#31 (86373326)`, `#32 (799d1a57)`, `#34 (b1d69d78)`, `#35 (c5a5513b)`, `#38 (41b631ae)`, `#44 (0761d490)`, `#45 (923fd797)`, `#46 (f0a0d953)`, `#47 (537d877f)`, `#48 (c48433b3)`, `#49 (ae37d82e)`, `#50 (b301b5e9)`, `#51 (8b8bf3ab)`, `#53 (73d4cef4)`, plus local staged `pr32_r4 (799d1a57)` & `pr34_r4 (5e87c179)` — ALL `RC=0`.
- **`audit-check`:** Full repo `PASS` (`107` files, `0` failures on both `aletheia-v2` and repo CLI) + isolated 2-file `--strict-ancestors --safety-scan` `PASS` (`2` files, `0` safety findings on both).

---

## 2. Verification of R3 Closures (`AL-PR35-VER-01..04`), Parity, Mutation, & Diff AST

- **`AL-PR35-VER-01` (Exponential YAML ReDoS):** **CLOSED** — `npx_40` `0.90 ms`, `npx_200` `3.55 ms`, `bunx_200` `3.69 ms`, `args_only_200` `3.52 ms`, `args_yes_200_other` `3.54 ms`, `two_space_200` `3.71 ms`, `trail_space_200` `3.73 ms`; all `25` compiled regexes in `safety.py` worst-case `0.243 ms` (`_CI_UNTRUSTED_HEAD_RE`). *(See `AL-PR35-R4-01` below for new quadratic inputs in `_scan_structured_auto_yes_config`.)*
- **`AL-PR35-VER-02` (`stop_tokens` in `_skip_wrapper_flag_args` / `_skip_xargs_options`):** **CLOSED** — all `14/14` terminator-bleed negative controls (`env -u \;`, `sudo -u \;`, `nice -n \;`, `stdbuf -o \;`, `xargs -I \;`, `xargs --arg-file \;`, `xargs-I \;`, `env -u +`, `timeout \;`, `exec -a \;`, both with delete-command and `-name` matching literal `rm`) return `clean=True`; all `3/3` chained positive controls still flagged (`find_exec_rm`).
- **`AL-PR35-VER-03` (`-9` boundary):** **CLOSED** — `_is_spaceless_xargs_rm_tail("-9...") == True`, `"-:..." == False`.
- **`AL-PR35-VER-04` (Reply refresh):** Fresh `origin/main (e750006f)`, `#31/#32/#34/#53`, and `0f5355bc` updated cleanly (except stale `53` -> `49` count noted in `AL-PR35-R4-03`).
- **4-Mode Parity + `-X int_max_str_digits=0`:** `test_safety_r5.py` `3/3 OK` ×5, `test_safety_evasions_r5.py` `7/7 OK` ×5, `tests/run_all.py` **`105/105 OK` ×4** (bit-identical stdout SHA-256 `f10d4290ec9d68b21f9aaae61824662bf09eaf234a79bfa9b997641d623bedf1`).
- **Live `aletheia mutate`:** **`29/29` (`100.0%`, `survived=0`, `truncated=False`, `verdict=PASS`)**.
- **Exhaustive Diff-Line AST (`origin/main...HEAD`):** `BoolOp` (`55` nodes) **`177/177` (`100.0%`, `survived=[]`)**; chained `Compare` **`253/253` (`100.0%`, `survived=[]`)**; combined **`430/430` (`100.0%`)**.

---

## 3. `3` Defects Caught in New R4 Code (`AL-PR35-R4-01..03`)

### 1. `AL-PR35-R4-01` [HIGH] — Quadratic $O(n^2)$ DoS in New `_scan_structured_auto_yes_config` (`aletheia/safety.py:1055-1086`)
- **Root Cause:** Although exponential regex backtracking is gone, `_scan_structured_auto_yes_config` contains two quadratic scans on repeated `args:` tokens well below `MAX_SCAN_FILE_BYTES = 2 MiB`:
  1. **Unclosed `[` scan (`L1061-1065`):** Every `"args: ["` without a following `"]"` calls `text.find("]", pos + 1)` to EOF and runs `_STRUCTURED_INLINE_YES_RE.search(text[pos + 1 : n])` over the full remaining tail of the file:
     - `"args: [" * 2000` (`14 KiB`): **`265.20 ms`**
     - `"args: [" * 5000` (`35 KiB`): **`1,622.36 ms`** (`6.12×` slower for `2.5×` size -> exact $O(n^2)$!)
  2. **Nested YAML `- args:` line walk (`L1066-1085`):** Every `args:` inside a `- args:` YAML list re-walks all remaining `-` lines to the end of the list:
     - `"args:\n" + "  - args:\n" * 1000` (`10 KiB`): **`247.03 ms`**
     - `"args:\n" + "  - args:\n" * 2000` (`20 KiB`): **`823.37 ms`**
     - `"args:\n" + "  - args:\n" * 4000` (`40 KiB`): **`3,052.13 ms`** (`3.71×` slower for `2×` size -> exact $O(n^2)$!)
- **Fix (~6 lines, guaranteed strictly $O(n)$):**
  - Track `bracket_floor = 0` and `yaml_floor = 0`:
    - For `[`: if `pos < bracket_floor`, skip re-scanning the already-visited unclosed/enclosing bracket range (or search with `close_idx = text.find("]", pos + 1)`; if `close_idx == -1`, set `bracket_floor = n` and skip scanning unclosed arrays, or bound the slice so each byte is visited at most once across all `[` matches). Note also `"args: [" * 5000 + "]"` — tracking `bracket_floor = end_pos` ensures strictly $O(n)$ on BOTH unclosed AND closed nested brackets!
    - For YAML `args:\n`: if `m_args.start() < yaml_floor`, skip (it is a list element inside an already-scanned YAML list block, not a new top-level `args:` mapping key), and set `yaml_floor = max(yaml_floor, end_pos)`.
  - Add `< 50 ms` regression tests for `"args: [" * 5000`, `"args: [" * 5000 + "]"`, and `"args:\n" + "  - args:\n" * 4000`.

### 2. `AL-PR35-R4-02` [MED] — Combined Short Auto-Yes Flag Regression (`-qy`/`-yq`) in Multi-Line YAML (`aletheia/safety.py:1080`)
- **Root Cause:** Line `1080` checks `if tok in ("-" + "y", "--" + "yes"):` instead of `_YES_FLAG_EXACT_RE.fullmatch(tok) is not None`, silently dropping combined short flags (`-qy`, `-yq`) in multi-line YAML `args:` lists that BOTH `origin/main` and R3 (`2ec35725`) detected (and that JSON and inline `[...]` still detect!).
- **Live Reproducers on `0f5355bc`:**
  - Multi-line YAML `command` = `npx` with `args:` item `"-q"+"y"` -> **`clean=True` (`[]`)** (REGRESSION vs `origin/main` and R3!)
  - Multi-line YAML `command` = `bunx` with `args:` item `"-q"+"y"` -> **`clean=True` (`[]`)** (REGRESSION vs R3!)
  - (Compare inline array `args: ["-q"+"y", "evil"]` under `npx` -> `clean=False` [`npx_auto_yes_structured_config`].)
- **Fix (1 line):** Change `aletheia/safety.py:1080` to `if _YES_FLAG_EXACT_RE.fullmatch(tok) is not None:` and add a combined-flag YAML regression test in `test_05`. *(Optional minor bonus: strip inline YAML `#` comments on `L1050` so `command` values followed by `# comment` also resolve cleanly.)*

### 3. `AL-PR35-R4-03` [LOW] — Stale `53 total` Count in `ALETHEIA_PR35_R2_REPLY.md:8`
- Line `8` still claims `` `tests/test_safety_r5.py` recovers all 5 previously dropped findings (`53` total) ``.
- Because `_scan_structured_auto_yes_config` cleanly eliminated cross-string regex double-counting (`L87..91` previously hit twice each + `L93` accidental backward match, while cleanly detecting `L92` and `L96`), live `scan_directory_safety_surface(tests/test_safety_r5.py)` on `0f5355bc` returns **`49` findings** (all `5` recovered quoted-subcommand `CYA-GAP-03` findings remain intact; structured `CYA-GAP-02` hits deduplicated cleanly from `11 -> 7`). Update line `8` from `53 total` to `49 total` when refreshing the reply for R5.

---

## 4. Clean-Room Hygiene Receipt

- Isolated `0o700` snap `v-al-pr35-r4` deleted (`V_AL_PR35_SNAPS=0`).
- Source repository `publish/aletheia-fix-safety-evasions/` untouched (`POST_HEAD=0f5355bcc485db476003cedb430035d3faffd4a0`, `POST_DIRTY=0`, `POST_PYC=0`).
- Zero GitHub writes/pushes; `AUDIT_LOG.md` untouched (per `#1839`).

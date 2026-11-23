# Clean-Room Adversarial Reviews: `Foundation-0/aletheia` PRs `#14`, `#15`, and `#16`

- **Repository:** `Foundation-0/aletheia` (`PUBLIC`, `isPrivate=false`)
- **Base `main` at PR authoring:** `c806a9604ad9ce1be19767d70296dd6055bfdbab`
- **Live `origin/main` (post-merge of `#14` & `#15`):** `bdacf67bf4db2441a7fe4f346805e32aab448960`
- **Action Summary (Live GitHub State Verified `2026-11-22`):**
  - **PR `#14` (`64d9d686`):** **`MERGED`** (`@razi-exo` approved `23:47:52Z`) — independently confirmed `APPROVE`-clean (`0` defects; byte-identical to GitHub `/licenses/apache-2.0`). **No live GitHub action required.**
  - **PR `#15` (`f88c1eda`):** **`MERGED`** (`@razi-exo` approved `23:48:03Z`) — **DO NOT post a PR review `REQUEST_CHANGES` on a merged PR.** Three live deterministic symlink escapes (`AL15-01`, `AL15-02`, `AL15-03`) still reproduce on live `main @ bdacf67b`; staged below as a ready-to-post **post-merge `COMMENT`** (and follow-up fix PR target).
  - **PR `#16` (`7a0ed339`):** **`OPEN`** (`draft=false`, `MERGEABLE`, `CHANGES_REQUESTED` by `@razi-exo` at `23:48:14Z` for `1e-999` underflow) — ready-to-post **`REQUEST_CHANGES`** adding **3 new live-reproduced blocking findings** (`AL16-01` uncaught `RecursionError` regression vs `main`, `AL16-02` unclosed `$`/code-span `\` silently skipping corrupt audit rows, `AL16-03` Ring-0 `dict`-key/`set` `1 -> True`/`1.0` bypass + `RecursionError`) plus corroboration of `AL16-04` (`1e-999` underflow).

---

## 0. Cross-PR Diffstat, File SHAs & Merge-Tree Matrix

| PR | Live State | Head SHA | Tree SHA | Diffstat (`git` / GH) | GHA Diff | `merge-tree` vs `c806a960` | `merge-tree` vs `bdacf67b` |
| :--- | :--- | :--- | :--- | :--- | ---: | :--- | :--- |
| **`#14`** | `MERGED` | `64d9d6863bb852e7e6e05a97e36145ad8409a46f` | `29e3d8a7...` | `1` file (`+90/-22` / `+91/-23`) | `0` | `RC=0` (`29e3d8a7...`) | merged |
| **`#15`** | `MERGED` | `f88c1edac461366a3ba2d5ca3ebb5507f1c1e46e` | `0d00091c...` | `3` files (`+289/-16`) | `0` | `RC=0` (`0d00091c...`) | merged |
| **`#16`** | `OPEN` | `7a0ed339f671c448b0b1a080d3d30e79496622b3` | `64e042af...` | `4` files (`+197/-8`) | `0` | `RC=0` (`64e042af...`) | `RC=0` (`09e4332c...`) |

Pairwise `git merge-tree --write-tree`: `(#14, #15) RC=0` (`86e09c70...`), `(#14, #16) RC=0` (`8d647e2a...`), `(#15, #16) RC=0` (`bd4f1cf0...`).

Exact touched blob `wc -lc` and SHA-256 digests:
- `pr14:LICENSE` (`202` L, `11,358` B): `c95bae1d1ce0235ecccd3560b772ec1efb97f348a79f0fbe0a634f0c2ccefe2c`
- `pr15:aletheia/installer.py` (`324` L, `14,525` B): `8fa993db48e87cf9a93e5f94ca5ebb7e13a71a10550b0fbed6cb9e6ef2664dcd`
- `pr15:aletheia/scaffold.py` (`209` L, `9,706` B): `80e57d3654fd5a862775953ef51d4886ededd5debce80cb6a8d9c004851ec62a`
- `pr15:tests/test_symlink_hardening.py` (`163` L, `7,868` B): `e74a2b42f6d7c80795251dd55109a9ad2306d19b6745811dd1504b119d5addae`
- `pr16:aletheia/audit_check.py` (`1,482` L, `63,959` B): `5b1be08eb9c6927babbfe807560e734575f28a046ff2a2ed86a0322233c312e8`
- `pr16:aletheia/ratchet.py` (`261` L, `11,821` B): `70c07baddd7900b0b79aecbabf5130d2571ead9851adc7af045aa623220fa6ed`
- `pr16:aletheia/strict_io.py` (`233` L, `8,865` B): `2e04fd47f86b29db93fbdc9f9afbae4ab688bd25da44be416da6a329fda9b0f8`
- `pr16:tests/test_aletheia_cli.py` (`1,968` L, `109,718` B): `f63a7e61fc0ed2d4d32477586b840e07cea591d6ff48a80a17b4818d9ebf0572`

---

## 1. PR `#14` (`64d9d686`) — `MERGED` (Independently Confirmed Clean; No GitHub Action Needed)

- **Clean-room check:** Compared `pr14:LICENSE` (`11,358` bytes, `202` lines, SHA-256 `c95bae1d1ce0235ecccd3560b772ec1efb97f348a79f0fbe0a634f0c2ccefe2c`) against `gh api /licenses/apache-2.0 --jq .body` (`11,358` bytes, identical SHA-256 `c95bae1d...`). **`EXACT_EQUAL: True`** (including the trailing blank line at `LICENSE:202` present verbatim in GitHub's template).
- **Hygiene & tests:** `aletheia audit-check LICENSE --strict-ancestors --safety-scan PASS` (`0` findings); 3-mode `unittest discover -s tests` (`-B`, `-O -B`, `-B -W error`) `45/45 OK` x3; all 8 GitHub CI checks `SUCCESS`. Already merged cleanly; no further posting required.

---

## 2. PR `#15` (`f88c1eda`) — `MERGED` -> Ready-to-Post Post-Merge `COMMENT` (3 Live Symlink Escapes Remaining on `main @ bdacf67b`)

> **Posting note:** PR `#15` is already `MERGED`. Post the block below as a **follow-up `COMMENT`** on `#15` (or open a follow-up issue/PR referencing `#13`/`#15`).

```markdown
## Post-Merge Clean-Room Security Audit (`f88c1edac461` / live `main @ bdacf67bf4db`)

PR `#15` cleanly closes the four symlink escapes described in its body (symlinked scaffold subdirectory/file below `root`, broken destination symlink in `install_adapter`, symlinked install subdirectory/leaf `dest`, and symlinked files/dirs inside `_collect_tree`), with `53/53` tests passing across `-B`, `-O -B`, and `-B -W error`, `8/8` passing in `tests/test_symlink_hardening.py` across all 3 modes, and `aletheia audit-check` passing on all 3 touched files.

However, live adversarial probing against both `f88c1eda` and post-merge `main @ bdacf67bf4db` confirmed **three deterministic symlink escapes still open** in `aletheia/scaffold.py` and `aletheia/installer.py` (all strictly within caller-controlled workspace/source trees, without touching OS symlinks such as macOS `/var -> /private/var`):

### 1. `aletheia/scaffold.py:122` — `init_workspace(target_dir)` never checks `target_dir` itself or its relative parent components before `.resolve()`

`installer.py:247-260` rejects `dest.is_symlink()` and relative symlinked components before calling `.resolve()`, but `scaffold.py:122` calls `root = target_dir.resolve()` immediately and only runs `_symlink_offenders(root, ...)` on paths *below* `root`.

**Live reproduction (confirmed on `main @ bdacf67b`):**
```python
import os, tempfile
from pathlib import Path
from aletheia.scaffold import init_workspace

with tempfile.TemporaryDirectory() as td:
    base = Path(td).resolve()
    outside = base / "outside"; outside.mkdir()

    # (a) target_dir itself is a symlink
    ws_link = base / "ws_link"
    ws_link.symlink_to(outside, target_is_directory=True)
    res_a = init_workspace(ws_link, domain="math")
    # Observed: res_a["status"] == "INITIALIZED", (outside / "aletheia.json").exists() == True

    # (b) relative target_dir traverses a symlinked parent component
    outside2 = base / "outside2"; outside2.mkdir()
    (base / "rel_link").symlink_to(outside2, target_is_directory=True)
    old = os.getcwd()
    try:
        os.chdir(base)
        res_b = init_workspace(Path("rel_link/ws"), domain="math")
        # Observed: res_b["status"] == "INITIALIZED", (outside2 / "ws" / "aletheia.json").exists() == True
    finally:
        os.chdir(old)
```

**Minimal fix:** Extract the pre-`resolve()` `target_dir.is_symlink()` + relative-component symlink guard into a shared helper and call it before `root = target_dir.resolve()` in `init_workspace`.

### 2. `aletheia/installer.py:237-241` — Default `install_adapter("antigravity", dest=None)` bypasses all symlink checks under `Path.cwd()`

When `dest is None` and `target == "antigravity"`, line 239 runs:
```python
dest_root = (Path.cwd() / ".agents" / "plugins" / "aletheia-research").resolve()
```
without checking `.agents`, `.agents/plugins`, or `aletheia-research` for symlinks.

**Live reproduction (confirmed on `main @ bdacf67b`):**
```python
import os, tempfile
from pathlib import Path
from aletheia.installer import install_adapter

with tempfile.TemporaryDirectory() as td:
    base = Path(td).resolve()
    outside = base / "outside"; outside.mkdir()
    cwd_dir = base / "cwd"; cwd_dir.mkdir()
    (cwd_dir / ".agents").symlink_to(outside, target_is_directory=True)
    old = os.getcwd()
    try:
        os.chdir(cwd_dir)
        res = install_adapter("antigravity", dest=None, force=True)
        # Observed: res["status"] == "INSTALLED",
        # (outside / "plugins" / "aletheia-research" / "plugin.json").exists() == True
    finally:
        os.chdir(old)
```

**Minimal fix:** Check `_symlink_offenders(Path.cwd(), [".agents/plugins/aletheia-research"])` before `.resolve()` when `dest is None` and `target == "antigravity"`.

### 3. `aletheia/installer.py:84-101, 146-215` — Symlinked source parent directories exfiltrate outside files, symlinked `source_dir` is followed, and broken source symlinks fall back silently

- `_read_source_text(path)` (`installer.py:94-101`) checks only `path.is_symlink()` on the leaf file, and `_collect_tree(src_dir)` checks only `src_dir.is_symlink()` and descendants — neither checks intermediate components below `repo_root` (`adapters`, `adapters/codex`, `adapters/cursor/.cursor/rules`, `adapters/gemini-cli`, `.agents`, `.agents/plugins`).
- `_detect_repo_root(source_dir)` (`installer.py:85-86`) calls `source_dir.resolve()` with no `source_dir.is_symlink()` guard.
- If `repo_root / "adapters" / "codex" / "AGENTS.md"` is a broken symlink, `.is_file()` returns `False` and `_build_install_plan` silently falls back to `repo_root / "AGENTS.md"` or `_EMBEDDED_AGENTS_MD` instead of raising `SYMLINK_REFUSED`.

**Live reproduction (confirmed on `main @ bdacf67b`):**
```python
import tempfile
from pathlib import Path
from aletheia.installer import install_adapter

with tempfile.TemporaryDirectory() as td:
    base = Path(td).resolve()
    outside = base / "outside"; outside.mkdir()
    (outside / "AGENTS.md").write_text("SECRET_ON_MAIN\n", encoding="utf-8")
    repo = base / "repo"; (repo / "adapters").mkdir(parents=True)
    (repo / "adapters" / "codex").symlink_to(outside, target_is_directory=True)
    dest = base / "dest"; dest.mkdir()
    res = install_adapter("codex", dest=dest, source_dir=repo)
    # Observed: res["status"] == "INSTALLED",
    # (dest / "AGENTS.md").read_text() == "SECRET_ON_MAIN\n"
```
The same bypass reproduces for `target="antigravity"` when `repo / ".agents"` is symlinked to an outside directory (`{"stolen":true}` copied into `dest/plugin.json`).

**Minimal fix:** Refuse `source_dir.is_symlink()` before `.resolve()`, and check `_symlink_offenders(repo_root, [rel])` (using `os.path.lexists` rather than `.is_file()` alone so broken source symlinks raise `SYMLINK_REFUSED` instead of falling back) for every candidate source path in `_build_install_plan`.

### Non-Blocking Defense-in-Depth Notes
- **Absolute `dest` with symlinked intermediate directory (`dest = base / "link_parent" / "sub"`):** Intentionally unchecked in `installer.py:243-260` (understandably avoiding OS symlinks like macOS `/var -> /private/var`), though caller-created symlinked parents still escape; documenting this limitation or checking non-system writable parents would tighten the contract.
- **TOCTOU window:** `write_lf_text` writes via `Path.write_bytes(...)` without `O_NOFOLLOW`; opening target files with `os.O_NOFOLLOW` on POSIX closes the race window between `lstat` and open.
```

---

## 3. PR `#16` (`7a0ed339`) — `OPEN` -> Ready-to-Post `REQUEST_CHANGES` Review Body

> **Posting note:** PR `#16` is currently `OPEN` (`MERGEABLE`, `HEAD=7a0ed339f671c448b0b1a080d3d30e79496622b3`, `git merge-tree` clean against live `main @ bdacf67b` -> tree `09e4332c...`). Post the block below as a live `REQUEST_CHANGES` review pinned to `7a0ed339f671c448b0b1a080d3d30e79496622b3`.

```markdown
## Verdict: `REQUEST_CHANGES` (Pinned to `7a0ed339f671c448b0b1a080d3d30e79496622b3`)

### What Passes Clean-Room Verification
- All 3 isolated R4 modes of `tests/run_all.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) pass (`tests_passed: true`, `0` bare asserts in package and tests), full `unittest discover -s tests` passes (`48/48 OK`), `aletheia audit-check .` passes (`88` files, `0` bare asserts/leaks/CRLF), and `aletheia audit-check --strict-ancestors --safety-scan` passes on all three modified package modules (`audit_check.py`, `ratchet.py`, `strict_io.py`).
- `git merge-tree --write-tree` is clean (`RC=0`) against both base `c806a960` and live post-merge `main @ bdacf67b`, with `0` workflow edits.
- The targeted cases in `test_36`–`test_38` (escaped/math/code pipes in `AUDIT-005`, `1e999`/`-1e999` overflow, lone surrogates, and top-level/list `1 -> True` / `1 -> 1.0` in `check_ring0_lock`) work as claimed.

However, live adversarial probing identified **three new blocking defects** directly inside the modified code (including a new `RecursionError` regression vs `main`), in addition to corroborating `@razi-exo`'s `1e-999` underflow finding:

### 1. [HIGH — Regression vs `main`] `aletheia/strict_io.py:40-51, 108`: Recursive `_require_no_lone_surrogates` crashes with uncaught `RecursionError` on deep JSON lists

`_require_no_lone_surrogates(obj)` is recursive and executes at line 108 **outside** the `try/except Exception` block (`lines 101-106`). Because CPython's C `_json` parses deeply nested JSON arrays without consuming Python stack frames (no Python list hook is registered), `json.loads` succeeds on depth `1000+` lists (which `main @ c806a960` accepted cleanly), and `_require_no_lone_surrogates` then crashes with an uncaught `RecursionError` instead of returning or raising `AletheiaError`.

**Live reproduction:**
```python
from aletheia.strict_io import loads_strict_json

loads_strict_json("[" * 1000 + "0" + "]" * 1000)
# On base main (c806a960): ACCEPTED
# On PR #16 (7a0ed339): UNCAUGHT RecursionError: maximum recursion depth exceeded
```

**Minimal fix:** Replace recursive `_require_no_lone_surrogates` with an iterative stack walk (`stack = [(value, 0)]`), enforcing an explicit depth cap (raising `AletheiaError("JSON_DEPTH_EXCEEDED", ...)` rather than crashing).

### 2. [HIGH] `aletheia/audit_check.py:246-315, 336-338`: `_split_audit_table_row` silently drops completely corrupt audit rows on any literal `$` or code-span trailing backslash

Two parser edge cases cause `_split_audit_table_row` to enter an unclosed span, swallowing every subsequent `|` delimiter so `len(cells) < 8` triggers `continue` at lines 337–338 and silently skips the corrupt row:
1. **Literal `$` (e.g., `$50`, `$PATH`):** Line 301 sets `in_math = True` unconditionally on any `$` even when no closing `$` exists on the line.
2. **Inline code span ending in `\` (e.g., `` `\` ``):** Line 258 handles backslash escapes **before** `elif code_len:` (`line 261`). In CommonMark/GFM, backslashes do not escape backticks inside code spans, so `` `\` `` consumes its own closing backtick and leaves `code_len = 1` open for the rest of the line.

**Live reproduction:**
```python
import tempfile
from pathlib import Path
from aletheia.audit_check import validate_audit_log_markdown
from aletheia.strict_io import write_lf_text

head = (
    "| Audit ID | Date | Author | Target | Gates | Oracle | Novelty | Verdict | Evidence |\n"
    "|---|---|---|---|---|---|---|---|---|\n"
    "| **AUDIT-001** | 2026-11-22 | a | clean | G1 | `exact` | `N1` | `VERIFIED` | ok |\n"
)
with tempfile.TemporaryDirectory() as td:
    p = Path(td) / "LOG.md"
    for bad_row in (
        "| **AUDIT-002** | 2026-11-22 | a | cost $50 run | G1 | exactitude | N20 | VERIFIED-ish | bad |\n",
        "| **AUDIT-003** | 2026-11-22 | a | escape `\\` char | G1 | exactitude | N20 | VERIFIED-ish | bad |\n",
    ):
        write_lf_text(p, head + bad_row)
        res = validate_audit_log_markdown(p)
        print(res["valid"], res["rows_checked"], res["errors"])
        # Observed for BOTH rows: True 1 []  (corrupt row silently skipped!)
```

**Minimal fix:**
1. Move `elif code_len:` ahead of the backslash-escape branch so backslashes inside backtick spans cannot eat closing backticks.
2. Only enter `in_math` / `code_len` when a matching closing delimiter exists later on the same line (otherwise emit the `$` or `` ` `` as literal text).
3. If `cells` has `< 8` columns on a line whose first cell matches `_AUDIT_ID_RE`, record an explicit `MALFORMED_AUDIT_ROW` error instead of silently `continue`-skipping it.

### 3. [HIGH] `aletheia/ratchet.py:37` (`aletheia/gates_v2.py:221-231`): `check_ring0_lock` still accepts `1 -> True` / `1 -> 1.0` tampering in `dict` keys and `set` elements, and crashes with uncaught `RecursionError` on deep configs

`_strict_typed_equal` compares dicts with `set(left.keys()) != set(right.keys())` (`gates_v2.py:226`), where Python equates `1 == True == 1.0`, and falls through to `left == right` for `set`/`frozenset`. It is also unboundedly recursive.

**Live reproduction:**
```python
from aletheia.ratchet import check_ring0_lock

check_ring0_lock({"gates": {1: "ok"}}, {"gates": {True: "ok"}})   # Observed: True (bypass!)
check_ring0_lock({"gates": {1: "ok"}}, {"gates": {1.0: "ok"}})    # Observed: True (bypass!)
check_ring0_lock({"gates": {1}}, {"gates": {True}})               # Observed: True (bypass!)
check_ring0_lock({"gates": {1}}, {"gates": {1.0}})                # Observed: True (bypass!)

deep = 0
for _ in range(1500):
    deep = [deep]
check_ring0_lock({"gates": deep}, {"gates": deep})                # Observed: uncaught RecursionError
```

**Minimal fix:** Make `_strict_typed_equal` iterative (stack-based), compare dict entries by `(type(k), k)` typed keys (`{(type(k), k): v ...}`), and compare `set`/`frozenset` via `{(type(x), x) ...}` (with a safe fallback for unhashable or non-finite values).

### 4. [MED — Corroborating `@razi-exo` `PRR_kwDOV2KVi88AAAABZohrNA`] `aletheia/strict_io.py:78-82`: Silent underflow of `1e-999` to `0.0`

Independently confirmed `loads_strict_json('{"x": 1e-999}')` returns `{'x': 0.0}` because `math.isfinite(float(s))` checks finiteness only after IEEE-754 underflow has already collapsed the nonzero literal to `0.0`. Rejecting nonzero mantissas that convert to `0.0` (e.g. `value == 0.0` when `Decimal(s) != 0` or any digit `1`–`9` appears before `e`/`E`) closes underflow cleanly without rejecting genuine `0.0` / `-0.0` / `0e-999`.

### Non-Blocking Note
- In `aletheia/audit_check.py:234-243`, trailing lookaheads omit `.`-followed-by-alphanumeric suffixes, so `VERIFIED.fake`, `exact.ly`, and `N2.5` are currently accepted; tightening to `(?![A-Za-z0-9_-]|\.[A-Za-z0-9])` (and `(?![A-Za-z0-9_/-]|\.[A-Za-z0-9])` for verdicts) rejects those while keeping sentence-final periods intact.
```

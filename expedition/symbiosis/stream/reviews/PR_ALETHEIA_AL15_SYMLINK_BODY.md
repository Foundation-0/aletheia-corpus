## Summary

Follow-up hardening to `#15` (`f88c1eda` / `#13`) closing three remaining deterministic symlink write/read escapes (`AL15-01`, `AL15-02`, `AL15-03`) still reproducible on `main @ 66fc0231df7c`:

1. **`AL15-01` (`aletheia/scaffold.py`):** Extracted `_require_no_symlink_target(target, role=...)` and invoked it **before** `target_dir.resolve()` in `init_workspace()`. Rejects symlinked `target_dir` (live or broken) and relative `target_dir` paths traversing a symlinked parent component (e.g., `Path("rel_link/ws")`) with `AletheiaError("SYMLINK_REFUSED")` regardless of `force=True`, while preserving absolute-path OS symlink tolerance (e.g., macOS `/var -> /private/var`).
2. **`AL15-02` (`aletheia/installer.py`):** When `dest is None` and `target == "antigravity"`, validates `.agents/plugins/aletheia-research` below `Path.cwd()` via `_symlink_offenders()` **before** `.resolve()`, blocking writes through symlinked `.agents`, `.agents/plugins`, or `aletheia-research` (live or broken, `dry_run=True/False`, `force=True/False`). Reuses shared `_require_no_symlink_target(dest, role="destination")` for explicit `dest`.
3. **`AL15-03` (`aletheia/installer.py`):** Hardened `_detect_repo_root(source_dir)` via `_require_no_symlink_target(source_dir, role="source directory")` and introduced `_resolve_source_path(repo_root, rel)` across all six targets (`antigravity`, `claude-code`, `codex`, `cursor`, `gemini-cli`, `repo`) in `_build_install_plan()`. Symlinked `source_dir`, symlinked intermediate source directories (`adapters/`, `adapters/codex`, `adapters/cursor/.cursor/rules`, `.agents/`), and broken source symlinks now fail closed with `AletheiaError("SYMLINK_REFUSED")` instead of exfiltrating outside files or silently falling back to bundled templates.

## Files Changed (`3` files, `+276/-38`, `0` workflow changes)

- `aletheia/scaffold.py` (`233` L, `10,824` B)
- `aletheia/installer.py` (`336` L, `14,670` B)
- `tests/test_symlink_hardening.py` (`365` L, `20,167` B) — adds assertion-free R5 regressions (`test_al15_01_*`, `test_al15_02_*`, `test_al15_03_*`) covering all three escape classes, broken source/destination symlinks, relative parent symlinks, and clean positive controls across all six targets.

## Verification

- **3-Mode Isolated R4 Self-Suite (`tests/run_all.py`):** `56/56` `unittest` tests (`OK`), `13/13` (`100.0%`) R5 fixture mutator kills, and `0` bare `assert`s across `-I -B`, `-I -O -B`, and `-I -B -W error`.
- **Focused Symlink Suite (`tests/test_symlink_hardening.py`):** `11/11 OK` identically across `-B`, `-O -B`, and `-B -W error`.
- **Modified-Line Mutation & AST `BoolOp` Coverage (`-O -B -W error`):**
  - `aletheia mutate` (`--max-mutants 0 --add-cwd`): **`2/2` (`100.0%`)** on `aletheia/scaffold.py` diff lines and **`3/3` (`100.0%`)** on `aletheia/installer.py` diff lines (**`5/5` `100.0%`**, `0` diff-line survivors).
  - Exhaustive diff-line AST `BoolOp` (`and` <-> `or`) sweep: **`0/0`** (`scaffold.py`) + **`6/6` (`100.0%`)** (`installer.py`).
- **Hygiene & Mergeability:**
  - `aletheia audit-check --strict-ancestors --safety-scan PASS` on all `3/3` touched files (`0` bare `assert`s, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` safety findings); `aletheia audit-check . --strict-ancestors PASS` on repo root (`100` files).
  - Clean `git merge-tree --write-tree` (`rc=0`) against `origin/main @ 66fc0231` (which includes merged `#12`) and all open PRs (`#16`, `#17`, `#18`, `#19`).

## Non-Blocking Scope Notes

- Matches `#15`'s explicit cross-platform boundary: absolute paths are checked at the leaf (`is_symlink()`) rather than walking system ancestors so OS-managed symlinks (e.g., macOS `/var -> /private/var`) do not false-positive.
- Refs `#15`, `#13`.

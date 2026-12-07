# Track S201 R1 Adversarial Audit Closure (`s201-r1-fixer-cpu`) — CPU-Only

## Mission
Close ALL `7 HIGH` + `8 MEDIUM` findings (and quick LOW hygiene items) in `$HOME/Projects/expedition/verification/reports/AUDIT-S201-RESEARCH-DAG-R1.md` (`25d7ee4a...`) inside `$HOME/Projects/expedition/track-s201-research-dag/`, zero GPU/PyTorch/Claude, zero touches to upstream `aletheia-s168-velocity-engine` or `AUDIT_LOG.md`.

## Required Closures (Read `AUDIT-S201-RESEARCH-DAG-R1.md` in Bounded `<=120L` Slices)
1. Close EVERY `H1..H7` and `M1..M8` finding with fail-closed exact stdlib logic (no bare `assert`s, no floats on trust paths, reject `bool` where `int` expected):
   - `H1`: `runner-strips` must reject stripped gates regardless of `runner_claimed_pass` (`False` or `True`).
   - `H2`: BiDi/RTL scanner must catch ALL directional controls including `U+061C`, `U+200E`, `U+200F`, balanced & unbalanced `U+2066..U+2069`, `U+202A..U+202E`, plus CSS/HTML RTL checks.
   - `H3`: Verify exact SHA-256 of extracted primary document excerpt/byte-span against anchored primary document content (never trust self-declared excerpt hashes).
   - `H4`: Fail closed on missing/empty DAG fields (zero fail-open `.get()` defaulting to empty pass).
   - `H5`: Harden snippet/numeric-claim detection against Unicode/non-ASCII digits/labels/formatting bypasses.
   - `H6`: Require verified, resolvable `ConflictNode` `proof_id` / evidence references (reject dangling or unverified IDs).
   - `H7`: Walk EVERY path component from `repo_root` down to leaf with `os.lstat` / `O_NOFOLLOW` (not leaf-only `lstat`) so intermediate symlink escapes fail closed!
   - Close all `M1..M8` findings documented in `AUDIT-S201-RESEARCH-DAG-R1.md`.
2. Add explicit adversarial **R5 must-fail regression tests** for EVERY SINGLE closed `H1..H7` and `M1..M8` finding in `test_research_dag.py` and `run_s201_check.py`.
3. Re-run and verify:
   - `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` bit-identical (`rederived == STAGE1_VERDICT.json`, `report == rendered`).
   - `aletheia mutate --max-mutants 0` (high/100% kill rate) + `unittest` all PASS.
   - `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s201-research-dag" --safety-scan --include-host-hygiene` PASS (`0` leaks/CRLF/asserts/findings).
   - Sync `STAGE1_REPORT.md` and `PATCH_READINESS_REPORT.md` to match the hardened code & exact new counts.

## Handoff
Keep worker context `< 300K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary listing `7/7 H + 8/8 M` closed, new R5/mutation counts, `3x -I` SHA-256, `audit-check` PASS, and updated file SHA-256s, AND call `swarm_wait` in the same final turn!

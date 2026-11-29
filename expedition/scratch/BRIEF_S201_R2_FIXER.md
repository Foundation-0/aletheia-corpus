# Track S201 R2 Final Adversarial Audit Closure (`s201-r2-fixer-cpu`) — CPU-Only

## Mission
Close the final `3 HIGH` + `7 MEDIUM` findings from `$HOME/Projects/expedition/verification/reports/AUDIT-S201-RESEARCH-DAG-R2.md` (`21685838...`) inside `$HOME/Projects/expedition/track-s201-research-dag/` so `S201` achieves `0H/0M` R3 PASS before `Foundation-0/aletheia` PR (zero GPU/PyTorch/Claude, zero touches to upstream `aletheia-s168-velocity-engine` or `AUDIT_LOG.md`).

## Required Closures (Read `AUDIT-S201-RESEARCH-DAG-R2.md` in Bounded `<=120L` Slices)
1. **Close ALL `3H` & `7M` cleanly & fail-closed (no bare `assert`s, no floats on trust paths):**
   - `R2-H1` (`:552`): Enforce content binding on whole-doc factual spans too (NEVER skip content binding when span covers the whole doc!).
   - `R2-H2` (`:531,545`): Replace substring/stopword overlap with strict token/word-boundary/exact-number+code binding so unrelated stopwords or substring collisions (`"1"` inside `"100"`) fail closed!
   - `R2-H3` (`:1449`): Run `ls-files` / full-ancestor `O_NOFOLLOW` + repo-containment verification EVEN when a `40`-hex pin is present (reject `../evil.lean|HEAD|speclean`!).
   - `R2-M1` (`:1561`): Validate pin key types cleanly without uncaught `TypeError` on mixed-type keys.
   - `R2-M2`: Close Lean lexer/pattern gaps (`custom!"{sorry}"`, `Grind.BVDecide`, `decide (config := ...)`).
   - `R2-M3..M7`: Close conflict link, `spec_sources`, `from_dict`, uncited claim, and Unicode normalization findings per `AUDIT-S201-RESEARCH-DAG-R2.md`.
2. Add explicit **R5 must-fail regression tests** for EVERY `R2-H1..H3` and `R2-M1..M7` finding!
3. Re-verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` bit-identical (`rederived == STAGE1_VERDICT.json`, `report == rendered`), `unittest`, `aletheia mutate --max-mutants 0` (100% kill target), and `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s201-research-dag" --safety-scan --include-host-hygiene` PASS (`0` leaks/CRLF/asserts/findings). Sync `STAGE1_REPORT.md` & `PATCH_READINESS_REPORT.md`.

## Handoff
Keep context `< 280K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`3/3 H + 7/7 M` closed, new R5/mutate counts, `3x -I` SHA-256, `audit-check` PASS, updated SHA-256s) AND call `swarm_wait` in the same final turn!

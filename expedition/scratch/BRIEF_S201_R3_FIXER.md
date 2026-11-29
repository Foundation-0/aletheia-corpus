# Track S201 R3 Final Surgical Closure (`s201-r3-fixer-cpu`) — CPU-Only

## Mission
Close the FINAL `2 HIGH` + `7 MEDIUM` items from `$HOME/Projects/expedition/verification/reports/AUDIT-S201-RESEARCH-DAG-R3.md` (`8f88f3f2...`) inside `$HOME/Projects/expedition/track-s201-research-dag/` (zero GPU/PyTorch/Claude, zero edits to upstream `aletheia-s168-velocity-engine` or `AUDIT_LOG.md`).

## Exact Closures (Read `AUDIT-S201-RESEARCH-DAG-R3.md` in Bounded `<=120L` Slices)
1. **`R3-H1` (`research_dag.py:752`):** Enforce `excerpt_neg <= claim_pol` (negation/polarity parity) on **whole-doc spans too** (NEVER bypass polarity check for whole-doc spans — `"the result is success"` against `b"the result is not success"` MUST FAIL!).
2. **`R3-H2` (`research_dag.py:759`):** Enforce the **`2/3` content-word overlap check on `claim_kind="numeric"` and `"code"` claims too** (in addition to exact numeric/code match — `"drug kills 94/100 patients"` against `b"accuracy 94/100 on held-out eval"` MUST FAIL!).
3. **`R3-M1..M7`:** Close ALL 7 non-blocking MEDIUMs cleanly (`PATCH_READINESS_REPORT.md:11` uncited prose alignment, 1-word OR topic, `"one"`/ordinals, git env isolation, synthetic LOWs alignment, bound `PREREG` verification, and `CalledProcessError` handling at `run_s201_check.py:522-527,1087`).
4. Add explicit **R5 must-fail regression tests** for `R3-H1`, `R3-H2`, and `R3-M1..M7` in `test_research_dag.py` and `run_s201_check.py`.
5. Re-verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` bit-identical (`rederived == STAGE1_VERDICT.json`, `report == rendered`), `unittest`, `aletheia mutate --max-mutants 0` (`100%` target), and `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s201-research-dag" --safety-scan --include-host-hygiene` PASS (`0` leaks/CRLF/asserts). Sync `STAGE1_REPORT.md` & `PATCH_READINESS_REPORT.md`.

## Handoff
Keep context `< 250K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`2/2 H + 7/7 M` closed, R5/mutate counts, `3x -I` SHA-256, `audit-check` PASS, updated SHA-256s) AND call `swarm_wait` in the same final turn!

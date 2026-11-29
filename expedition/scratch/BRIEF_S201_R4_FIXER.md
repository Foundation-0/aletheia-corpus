# Track S201 R4 Final 1-HIGH Closure (`s201-r4-fixer-cpu`) — CPU-Only

## Mission
Close the SINGLE remaining HIGH (`R4-H1`) + `3` MEDIUMs (`R4-M1..M3`) from `$HOME/Projects/expedition/verification/reports/AUDIT-S201-RESEARCH-DAG-R4.md` (`f83a4fd4...`) inside `$HOME/Projects/expedition/track-s201-research-dag/` (zero GPU/PyTorch/Claude, zero edits to upstream `aletheia-s168-velocity-engine` or `AUDIT_LOG.md`).

## Exact Closures (Read `AUDIT-S201-RESEARCH-DAG-R4.md` in Bounded `<=120L` Slices)
1. **`R4-H1` (`research_dag.py:545-548, 806`):**
   - Handle English negation contractions (`isn't`, `doesn't`, `don't`, `didn't`, `wasn't`, `weren't`, `won't`, `can't`, `couldn't`, `shouldn't`, `wouldn't`, `haven't`, `hasn't`, `hadn't`, `aren't`, `ain't`, with straight `'` or curly `\u2019` apostrophes!) in BOTH claim and excerpt directions!
   - Reject/flag mixed-script Latin+Cyrillic/Greek confusable homoglyphs (`n\u043et`, etc.) cleanly (fail closed on confusable/spoofed negation tokens!).
   - Fix `:806` sentence/clause splitting so `\n` does NOT hide negation across adjacent lines (`"...patient\nnot disease"` MUST be caught!).
2. **`R4-M1..M3`:**
   - `R4-M1`: Tighten conflict whole-doc signature opposition so benign run labels like `(run 1)` vs `(run 2)` don't trivially pass as opposing proof without genuine polarity/value opposition!
   - `R4-M2`: Handle 1-char code/math identifiers cleanly (`fn_ok(x)` / `x 94/100`) without breaking numeric/code binding!
   - `R4-M3`: Add Syriac (`U+0700..U+074F`) & Thaana (`U+0780..U+07BF`) RTL Unicode ranges to `check_rtl_bidi_safety`!
3. Add explicit **R5 must-fail regression tests** for `R4-H1` (contractions, Cyrillic `n\u043et`, `\n`-split) and `R4-M1..M3` in `test_research_dag.py` and `run_s201_check.py`.
4. Re-verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` bit-identical (`rederived == STAGE1_VERDICT.json`, `report == rendered`), `unittest`, `aletheia mutate --max-mutants 0` (`100%` target), and `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s201-research-dag" --safety-scan --include-host-hygiene` PASS (`0` leaks/CRLF/asserts). Sync `STAGE1_REPORT.md` & `PATCH_READINESS_REPORT.md`.

## Handoff
Keep context `< 220K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`1/1 H + 3/3 M` closed, R5/mutate counts, `3x -I` SHA-256, `audit-check` PASS, updated SHA-256s) AND call `swarm_wait` in the same final turn!

# Track S201 R6 Universal Final Closure (`s201-r6-final-cpu`) — CPU-Only

## Mission
Close the SINGLE remaining HIGH (`R6-H1`) + `2` MEDIUMs (`R6-M1`, `R6-M2`) from `$HOME/Projects/expedition/verification/reports/AUDIT-S201-RESEARCH-DAG-R6.md` (`2e0ef20f...`) inside `$HOME/Projects/expedition/track-s201-research-dag/` cleanly and PERMANENTLY (zero GPU/PyTorch/Claude, zero edits to upstream `aletheia-s168-velocity-engine` or `AUDIT_LOG.md`).

## Exact Universal Closures (Read `AUDIT-S201-RESEARCH-DAG-R6.md` in Bounded `<=120L` Slices)
1. **`R6-H1` (Universal Combining/Blank/Mixed-ASCII Token Rejection):**
   - Reject ANY character with `unicodedata.category(ch) in {"Cf", "Mn", "Mc", "Me", "Cc", "Cs"}` (except standard whitespace `\n`/`\r`/`\t`) OR blank-spoof chars (`U+2800`, `U+3164`, `U+115F`, `U+1160`, `U+FFA0`) across claims, excerpts, primary_docs, AND metadata! (Wait: preserve legitimate RTL diacritics ONLY inside dedicated `check_rtl_bidi_safety` RTL blocks if RTL tests need them — inside Latin/ASCII verification tokens, reject ANY combining mark `Mn`/`Mc`/`Me` or non-ASCII character mixed into an ASCII-Latin word like `n\u0307ot`, `no\u0308t`, `n\u0336ot`, `\u019eot`, `CGJ U+034F`, `U+2800`!).
   - Specifically ensure if a token mixes ASCII `[A-Za-z]` with ANY non-ASCII letter/mark (`not ch.isascii()`) OR if NFKD decomposition reveals hidden combining marks on ASCII base letters, it FAILS CLOSED as `CONFUSABLE_OR_COMBINING_MARK`! That closes EVERY Unicode combining-mark, blank, and Latin-extended spoof in one permanent structural rule!
2. **`R6-M1`:** Preserve single-letter symbolic variable `"a"` in ALL algebraic/label contexts (`a: 94/100`, `a/100`, `a+1=94/100`, `a+1 = 94`, `a, b 94/100`) — never discard `"a"` when adjacent to math operators/punctuation/numeric claims!
3. **`R6-M2`:** Catch negated short replies like `"Not really."`, `"Not always."`, `"Not necessarily."`, `"Not quite."` at `:1031-1037` AND handle `\n`-no-punct splits cleanly.
4. Add explicit R5 must-fail regressions for `R6-H1` (`n\u0307ot`, `CGJ U+034F`, `U+2800`, `\u019eot`) and `R6-M1`/`R6-M2`, verify `unittest`, `aletheia mutate --max-mutants 0` (`100%` kill), `3x -I` bit-identical `--check` (`rederived == STAGE1_VERDICT.json`, `report == rendered`), and `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s201-research-dag" --safety-scan --include-host-hygiene` PASS!

## Handoff
Keep context `< 220K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`1/1 H + 2/2 M` closed, R5/mutate counts, `3x -I` SHA-256, `audit-check` PASS, updated SHA-256s) AND call `swarm_wait` in the same final turn!

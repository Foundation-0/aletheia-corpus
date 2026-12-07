# Track S201 R5 Universal Unicode Normalization & Final Closure (`s201-r5-universal-cpu`) — CPU-Only

## Mission
Close BOTH `R5-H1` and `R5-H2` + `R5-M1..M5` from `$HOME/Projects/expedition/verification/reports/AUDIT-S201-RESEARCH-DAG-R5.md` (`95097d2f...`) inside `$HOME/Projects/expedition/track-s201-research-dag/` with **ONE universal Unicode canonicalization pipeline** (ending regex whack-a-mole permanently!), zero GPU/PyTorch/Claude, zero edits to upstream `aletheia-s168-velocity-engine` or `AUDIT_LOG.md`.

## Exact Universal Closures (Read `AUDIT-S201-RESEARCH-DAG-R5.md` in Bounded `<=120L` Slices)
1. **`R5-H1` (Universal Hidden-Unicode Guard on `primary_docs` & Excerpts Too):** Apply `_ALL_HIDDEN_UNICODE` / Unicode category `Cf` (`format`, incl. `U+200B..U+200F`, `U+FEFF`, `U+2060..U+206F`, `U+00AD`, etc.) detection & rejection across BOTH claim AND `primary_docs`/excerpt text so `n\u200bot` / `n\u200fot` ALWAYS fail closed!
2. **`R5-H2` (Universal NFKC + Non-ASCII Confusable Rejection):** Apply `unicodedata.normalize("NFKC", ...)` before tokenization/matching AND reject ANY mixed-script / non-ASCII compatibility-decomposed / math-alphanumeric / fullwidth / small-caps / Cyrillic / Greek confusable inside Latin tokens (e.g., reject when `token != unicodedata.normalize("NFKC", token)` or mixed Unicode script blocks appear inside a single word!). This universally kills fullwidth, math-bold, small-caps, Cyrillic, Greek, and zero-width spoofs in ~15 lines!
3. **`R5-M1..M5`:**
   - `R5-M1`: Never treat 1-letter variable `"a"` in code/math assignments (`a=94/100`) as a discarded English stopword!
   - `R5-M2`: Allow whitespace/newlines inside function call args (`fn_ok(\nx)`)!
   - `R5-M3`/`R5-M4`: Reject `run_1`/`run_2` underscore run-label spoofs and tighten whole-doc conflict fallback!
   - `R5-M5`: Normalize backtick/acute/fullwidth apostrophes (`\``, `\u00b4`, `\uff07`) and split `"isn t"` / `"doesn t"` contractions cleanly!
4. **Honest Law-4 Scope Note:** Explicitly state in `STAGE1_REPORT.md` & `PATCH_READINESS_REPORT.md` that structural DAG/budget/SHA-256/BiDi/`O_NOFOLLOW` gates are exact deterministic security checks, whereas English polarity/semantic-overlap heuristics are defense-in-depth lexical sanity guards (not an adversarial NLI prover).
5. Add explicit R5 must-fail regressions for `R5-H1..H2` & `R5-M1..M5`, verify `unittest`, `aletheia mutate --max-mutants 0` (`100%` target), `3x -I` bit-identical `--check` (`rederived == STAGE1_VERDICT.json`, `report == rendered`), and `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s201-research-dag" --safety-scan --include-host-hygiene` PASS!

## Handoff
Keep context `< 220K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`2/2 H + 5/5 M` closed via universal `NFKC`+`Cf`, R5/mutate counts, `3x -I` SHA-256, `audit-check` PASS, updated SHA-256s) AND call `swarm_wait` in the same final turn!

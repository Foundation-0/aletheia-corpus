# Brief: R7 Final 3-P1 Closure for `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit @ ee0456ba`) — ZERO PUSH!

## Mission
Close the final **3 tiny host-reproduced `P1`s** (+ P2-1 `'Ignore\xffall'`) from `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R6_DEC04.md` inside `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` (`feat/cs33-cs34-cite-audit`) with ZERO regressions!

## Hard Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
- **STRICT ZERO REMOTE PUSHES / ZERO PUBLIC PRs (`isPrivate==false`).**
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, ZERO host paths, ZERO bare `assert`s, `PYCACHE=0`, `.lake=0`.**

## Exact 4 Surgical Fixes (Read `AUDIT_WAVE_B_ALETHEIA_R6_DEC04.md` in `<=120L` slices first!)
1. **`P1-1` (Chained `/ExtGState` indirect ref `8->9->5`):** Follow chained indirect refs (`N G R`) up to bounded depth `8` with cycle detection; if cycle/depth exceeded or unresolvable, fail-closed (`QUARANTINE`)! Add exact regression test for `8->9->5` chain!
2. **`P1-2` (`body.find(b"stream")` truncated at `/Title (stream)`):** Find `stream` keyword ONLY outside PDF literal strings `(...)`, hex strings `<...>`, and comments `%...` (respecting balanced parens and `\\`/`\)`, using our token scanner!). Add exact regression test with `/Title (stream)`!
3. **`P1-3` (`'a\u0301'` DP RAM `271 MB` / `457 MB` PDF):** Bound DP resegmentation memory strictly (`O(1)` sliding window / cap DP segments / cap decoded output length & avoid building giant intermediate lists or `N×K` tables so `200K` `'a\u0301'` or `4.6 KB` PDF stays `< 10 MB` RSS/tracemalloc peak and `< 0.2s`!). Verify with `tracemalloc` regression test!
4. **`P2-1` (PDF string `\xff` `'Ignore\xffall'`):** Strip/treat non-ASCII high bytes / replacement `U+FFFD` cleanly across text views (never let `\xff` glue or hide prompt-injection tokens!), and add regression test for `'Ignore\xffall'`!

## Verification & Handoff
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `tests/run_all.py` + `cite_witness` + `sop12` + `law2b` (bit-exact stdout, `0` bare `assert`s).
- Run `aletheia mutate` on `cite_witness.py`, `sop12_guard.py`, `law2b_rescue_guard.py` (`100%` kill rate, `0` survivors!).
- Verify Lean `4.36.0` `Sop12` `11/11 []` & `Law2b` `11/11 []` `leanchecker --fresh RC=0` + `audit-check --safety-scan --include-host-hygiene` PASS (`0` leaks/host paths/pycache/.lake).
- Commit cleanly on `feat/cs33-cs34-cite-audit` (`0` remote pushes!) and write receipt to `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_R7_FIX_RECEIPT.md`.
- In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt path, SHA-256, new commit SHA, `tracemalloc` peak proof, and test/mutate summary, then call `swarm_wait`.

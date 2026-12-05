# Brief: R2 Hardening Fix for Wave B P0 `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit`) — Fix ALL 4 P0 + 13 P1

## Mission
Fix EVERY SINGLE `P0` (`4/4`), `P1` (`13/13`), and worthwhile `P2` finding from `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_DEC04.md` on the staged local branch `feat/cs33-cs34-cite-audit` inside `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` — **ZERO REMOTE PUSHES**!

## Hard Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
- **ZERO REMOTE PUSHES / ZERO PUBLIC PRs (`isPrivate==false`).**
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, ZERO host paths, ZERO bare `assert`s.**
- Follow ALL hardened security/parser disciplines from `AGENTS.md` Rule 11 (`O_RDONLY|O_NOFOLLOW|O_NONBLOCK`, `O_DIRECTORY|O_NOFOLLOW` component walk, `fstat` regular-file check, zero quadratic regex ReDoS, fail-closed `zlib` / `#xx` PDF hex names / `7 Tr` / split-`Tj` / `/ObjStm` / `\r` stream, nested/string/char/interp-aware Lean lexer, strict JSON types, zero hardcoded `True` stubs, non-zero exit on `WARNING`/fail-closed checks).

## Exact Steps
1. **Read `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_DEC04.md`** (in `<=120L` slices) and extract the complete checklist of all `4` `P0`, `13` `P1`, and `7` `P2` items with exact file+line locations and host reproductions.
2. **Fix 100% of `P0` (`4/4`) and `P1` (`13/13`) (plus clean `P2`s where low-risk):**
   - **`P0-1`:** Eliminate ALL `O(N²)` regex ReDoS in PDF parsing (`cite_witness.py`) — replace vulnerable regexes with linear-time tokenizers/bounded scans; add a regression test verifying `30KB` adversarial PDF finishes in `<50 ms`!
   - **`P0-2` & `P0-3`:** Enforce `O_DIRECTORY|O_NOFOLLOW` full component walk + `O_RDONLY|O_NOFOLLOW|O_NONBLOCK` + `fstat` (`S_ISREG` + device/inode parity) across ALL file readers in `cite_witness.py`, `_strict_zone_b`, `sop12_guard.py`, `law2b_rescue_guard.py`, and `verify_*.py` (test FIFO non-blocking rejection & symlink-parent rejection!).
   - **`P0-4`:** Close EVERY Zone-B PDF airlock bypass: fail-closed on `zlib.error` / decompression bomb, decode PDF `#XX` hex escapes in names (`/F#6cateDecode` -> `/FlateDecode`), handle `\r`-only stream terminators, decode PDF hex/octal string literals + nested `(ET)` parentheses + split-`Tj`/`TJ` runs, scan `/ObjStm` & `/JS`/`/JavaScript`, detect `7 Tr` invisible text & off-page/zero-scale `Tm` transforms!
   - **`P1` (`13/13`):** Fix Lean lexer (`r#"\""#`, `s!"{sorry}"`, same-line `axiom`), remove ANY `True`-stub or static-mode `PASS` inflation in `verify_*.py`, support/guard `lakefile.lean`, validate `/EF`/metadata types strictly, handle malformed manifests without crashing + never override `--require-zero-axioms`, fix scientific notation (`1.5e-3`) & Unicode minus (`U+2212`), close CS-33/CS-34 & homoglyph bypasses, and fix exit codes so fail/warning policies fail closed cleanly!
3. **Adversarial Regression Suite + Full Verification Gate:**
   - Add explicit regression tests (in `test_cite_witness.py` and the guard/verifier test suites) reproducing EVERY SINGLE `P0` and `P1` attack vector and proving it is now blocked!
   - Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `run_all.py` + `test_cite_witness.py` + `verify_*.py` (zero bare `assert`s).
   - Run `mutate` on `cite_witness.py`, `sop12_guard.py`, `law2b_rescue_guard.py` (target `100%` kill rate, no surviving mutants!).
   - Run `leanchecker --fresh` (`RC=0`) on both Lean suites (`Sop12ZeroDrop.lean` `11/11 []`, `Law2bTransformRescue.lean` `11/11 []`).
   - Run `audit-check` (`--safety-scan --include-host-hygiene`) on all changed files + full repo (`PASS`, `0` leaks/host paths/pycache).
   - Commit cleanly as R2 hardening commit on `feat/cs33-cs34-cite-audit` (ZERO remote push!).
4. **Deliverable & Handoff:**
   - Write remediation receipt to `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_R2_FIX_RECEIPT.md` mapping every single `P0-1..4` and `P1-1..13` to exact fix location + regression test + verification log + new commit SHA.
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt path, SHA-256, new commit SHA, and test/mutate/Lean summary, then call `swarm_wait`.

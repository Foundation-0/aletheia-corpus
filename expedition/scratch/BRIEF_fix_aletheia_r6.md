# Brief: R6 Surgical 2-Item Fix for `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit @ ddf331ea`) — ZERO PUSH!

## Mission
Fix the exact **1 P0 + 1 P1** (plus clean P2s) from `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R5_DEC04.md` inside `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` (`feat/cs33-cs34-cite-audit`) with clean, `O(N)` non-exponential architecture!

## Hard Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
- **STRICT ZERO REMOTE PUSHES / ZERO PUBLIC PRs (`isPrivate==false`).**
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, ZERO host paths, ZERO bare `assert`s, `PYCACHE=0`, `.lake=0`.**

## Exact 2 Blockers to Eliminate Permanently (Read `AUDIT_WAVE_B_ALETHEIA_R5_DEC04.md` in `<=120L` slices first!)
1. **`P0-1` (`_strict_zone_b.py` `normalize_guard_text_views` `n_cps > 4` bug):**
   - Eliminate any fragile `n_cps > 4` subset-dropping cliff!
   - Always generate a bounded, deterministic, `O(N)` set of views covering ALL combinations regardless of how many distinct codepoints appear (`5`, `10`, `50` `Mn`/`Cf`/`Cc`/`Lo` codepoints!):
     - Full strip of ALL evasion chars (`""`)
     - Full space-replacement of ALL evasion char runs (`" "`)
     - **Class-level partition views** (there are only `4` fixed classes: `Cc`, `Cf`, `Mn/Mc/Me`, `Lo/So-filler` → at most `2^4 = 16` fixed class subsets mapping each class to `""` vs `" "` — **independent of `n_cps`!**, so `5` distinct `Mn` codepoints or `20` mixed `Mn`+`Cf`+`Cc`+`Lo` codepoints are ALL handled in `<=16` fixed `O(N)` views, ZERO `n_cps > 4` drop, ZERO `80×` tuple RAM blowup!).
     - Add explicit regression tests with **5+ distinct `Mn` codepoints** (and mixed `5-Mn + Cf + Cc + Lo`) proving Zone-B (raw & PDF `Tj`), CS-33, and CS-34 ALL detect them cleanly!
2. **`P1-1` (`cite_witness.py` `O(N²)` indirect alpha re-tokenization — `46.91s` at `1k` refs):**
   - Build a single-pass `O(N)` pre-indexed dictionary mapping `(obj_num, gen) -> obj_body_bytes` ONCE per PDF (plus `/ObjStm` once; handle duplicate object numbers safely by tracking ALL definitions and failing closed if ANY definition has stealth alpha `<=0.05` or malformed!).
   - Look up every `/ca N G R` / `/CA N G R` in **`O(1)`** time (never re-tokenize the PDF per ref!).
   - Add an explicit timing regression test verifying `1,000` `/ca` indirect refs (`~0.15 MB`) finish in **`< 0.5s`** (down from `46.91s`!)!
3. **Clean `P2`s (if trivial & zero-risk):** Fix `write_lf_text` leaf `ino`/`O_TRUNC` safety + `walk_regular_files_nofollow` `sub_dirs` pop cleanup so zero P2s linger.

## Verification & Handoff
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `tests/run_all.py` + `cite_witness` + `sop12` + `law2b` (bit-exact stdout, `0` bare `assert`s).
- Run `aletheia mutate` on `cite_witness.py`, `sop12_guard.py`, `law2b_rescue_guard.py` (`100%` kill rate, `0` survivors!).
- Verify Lean `4.36.0` `Sop12` `11/11 []` & `Law2b` `11/11 []` `leanchecker --fresh RC=0` + `audit-check --safety-scan --include-host-hygiene` PASS (`0` leaks/host paths/pycache/.lake).
- Commit cleanly on `feat/cs33-cs34-cite-audit` (`0` remote pushes!) and write receipt to `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_R6_FIX_RECEIPT.md`.
- In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt path, SHA-256, new commit SHA, timing proof (`1k` refs `<0.5s`), and test/mutate summary, then call `swarm_wait`.

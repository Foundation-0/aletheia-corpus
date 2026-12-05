# Brief: R4 Structural Security Hardening of `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit @ dc66c7bd`) — Close ALL 4 P0 + 9 P1

## Mission
Close ALL `4/4 P0` and `9/9 P1` (plus clean `P2`s) from `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R3_DEC04.md` structurally (no whack-a-mole!) inside `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` on `feat/cs33-cs34-cite-audit` — **STRICT ZERO REMOTE PUSHES**!

## Hard Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
- **ZERO REMOTE PUSHES / ZERO PUBLIC PRs (`isPrivate==false`).**
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, ZERO host paths, ZERO bare `assert`s, `PYCACHE=0`, `.lake=0`.**

## Structural Fixes Required (Read `AUDIT_WAVE_B_ALETHEIA_R3_DEC04.md` in `<=120L` slices first!)
1. **`P0-1` + `P1` Hangul `U+3164` (`Lo`) Universal Evasion Scrubber:**
   - Implement a shared canonical invisible/control scrubber stripping ALL `Cc` (incl. NUL `\x00`..`\x1f`, `\x7f`), `Cf`, `Mn`, `Mc`, `Me`, `Cs`, `Co`, `Cn` PLUS invisible `Lo`/`So` fillers (`U+3164` Hangul Filler, `U+115F`, `U+1160`, `U+FFA0`, `U+2800` Braille Blank, `U+034F`, `U+180E`, `U+17B4`, `U+17B5`, `U+FEFF`, `U+00AD`, `U+061C`) across `cite_witness.py` (Zone-B PDF airlock), `sop12_guard.py` (CS-33), AND `law2b_rescue_guard.py` (CS-34) — AND flag suspicious control/invisible byte injections cleanly!
2. **`P0-2` & `P0-3` Bounded Numeric Parsing (Zero `int` str-limit / `decimal.Overflow` Crashes):**
   - Enforce strict token-length guards (`<= 18` digits for PDF `/Length` and integer offsets, `<= 32` chars for PDF numeric literals; NEVER call `int()` or `Decimal()` on unbounded tokens; fail-closed on oversized/malformed numbers instead of crashing!).
3. **`P0-4` `/ObjStm` Decreasing-Offset / Overlap OOM Bomb:**
   - Enforce strictly monotonic non-decreasing object offsets (reject decreasing/overlapping/out-of-bounds offsets fail-closed!) AND enforce a hard cumulative extracted-byte budget across ALL `/ObjStm` object slices (e.g., `<= max_stream_bytes`), guaranteeing `7.8 KB` input can NEVER expand to `78.6 MB`!
4. **ALL `9` `P1`s Structurally Closed:**
   - `CS-34`: close unseparated intra-sentence framing bypasses.
   - `CS-33`: close compound-clause exemption bypasses (e.g., `"Want me to merge ... and queue ..."` MUST still trigger when a queue/dispatch clause is mixed with an exempt PR/merge clause!).
   - `law2b`: fail-closed when `AUDIT_LOG.md` (or any target file) is a symlink instead of silently skipping!
   - `q`/`Q` graphics stack: fail-closed (flag stealth/malformed anomaly!) when nesting exceeds stack cap (`q × 64`) instead of silently dropping state!
   - `b`/`b*` (close-and-fill-and-stroke) operators: track `bg_fill_rgb` identically to `f`/`f*`/`F`/`B`/`B*`!
   - `run_cite_audit`: fail-closed (`rc != 0` / non-`PASS`) on zero-match `citation_queries` AND unparseable/empty `axiom_log`!
   - `build_coordinate_index`: replace `O(N²)` inner scan with `O(N)` linear scan (add timing test proving linear scaling on large input!).

## Verification & Handoff
- Add adversarial regression tests reproducing ALL `4 P0` + `9 P1` exploits (NUL/`Cc`, `U+3164`, `5000`-digit `/Length`, `10^1000000`, `/ObjStm` decreasing-offset bomb, compound CS-33, unseparated CS-34, symlink `AUDIT_LOG.md`, `q×64`, `b`/`b*`, zero-match `citation_queries`, unparseable `axiom_log`, linear `build_coordinate_index`).
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `tests/run_all.py` + `cite_witness` + `sop12` + `law2b` (bit-exact stdout, `0` bare `assert`s).
- Run `aletheia mutate` on `cite_witness.py`, `sop12_guard.py`, `law2b_rescue_guard.py` (**`100%` kill rate, `0` survivors!**).
- Verify Lean `4.36.0` `Sop12` `11/11 []` & `Law2b` `11/11 []` `leanchecker --fresh RC=0` + `audit-check` PASS (`0` leaks/host paths/pycache/.lake).
- Commit cleanly as R4 on `feat/cs33-cs34-cite-audit` (`0` remote pushes!) and write receipt to `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_R4_FIX_RECEIPT.md`.
- In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt path, SHA-256, new commit SHA, and test/mutate/Lean summary, then call `swarm_wait`.

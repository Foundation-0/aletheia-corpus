# Brief: R5 Final 2-P1 Surgical Closure for `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit @ 0fba6017`) — ZERO PUSH!

## Mission
Close the final **2 host-reproduced `P1`s** and **3 tiny `P2`s** from `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R4_DEC04.md` inside `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` (`feat/cs33-cs34-cite-audit`) so `aletheia` achieves unanimous **`3/3 BLINDED PASS` (`P0=0 | P1=0`)**!

## Hard Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
- **STRICT ZERO REMOTE PUSHES / ZERO PUBLIC PRs (`isPrivate==false`).**
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, ZERO host paths, ZERO bare `assert`s, `PYCACHE=0`, `.lake=0`.**

## Exact 5 Surgical Fixes (Read `AUDIT_WAVE_B_ALETHEIA_R4_DEC04.md` in `<=120L` slices first!)
1. **`P1-1` (`cite_witness.py:151,1639-1724`):** Handle indirect `/ca N G R` and `/CA N G R` references inside PDF ExtGState dicts (resolve indirect numeric object value when present, AND fail-closed flag stealth/unresolvable `/ca`/`/CA` indirect ref whenever value `< 0.1` or unresolvable!). Add exact regression test for `/ca 7 0 R`!
2. **`P1-2` (`_strict_zone_b.py:771-828`):** Make `normalize_guard_text_views` fully symmetric across ALL invisible/control evasion classes (`Cf`, `Cc`, `Mn`/`Mc`/`Me`, `Lo`-fillers like `U+3164`) so mixed `Cf`-inter + `Cc`/`Lo`-intra combinations are caught identically in both CS-33 (`sop12_guard.py`) and CS-34 (`law2b_rescue_guard.py`)! Add exact regression test reproducing `Cf`-inter + `Cc`/`Lo`-intra!
3. **`P2-1`:** `write_lf_text` ancestor symlink check (`O_DIRECTORY|O_NOFOLLOW` walk).
4. **`P2-2`:** `walk_regular_files_nofollow` ensure all opened `sub_dirs` fds are closed in `finally` on error (zero fd leak!).
5. **`P2-3`:** `diagnose.py` explicit `errors="replace"` (or clean safe UTF-8 decoding as noted in R4 report).

## Verification & Handoff
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `tests/run_all.py` + `cite_witness` + `sop12` + `law2b` (bit-exact stdout, `0` bare `assert`s).
- Run `aletheia mutate` on `cite_witness.py`, `sop12_guard.py`, `law2b_rescue_guard.py` (`100%` kill rate, `0` survivors!).
- Verify Lean `4.36.0` `Sop12` `11/11 []` & `Law2b` `11/11 []` `leanchecker --fresh RC=0` + `audit-check --safety-scan --include-host-hygiene` PASS (`0` leaks/host paths/pycache/.lake).
- Commit cleanly on `feat/cs33-cs34-cite-audit` (`0` remote pushes!) and write receipt to `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_R5_FIX_RECEIPT.md`.
- In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt path, SHA-256, new commit SHA, and test/mutate summary, then call `swarm_wait`.

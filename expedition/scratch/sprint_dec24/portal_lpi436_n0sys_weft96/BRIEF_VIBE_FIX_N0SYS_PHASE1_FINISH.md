# VIBE-FIX-N0SYS-PHASE1-FINISH · Complete Remaining Audit Fixes, Mutation Suite, R4 Replay & Receipt

## Context
A prior run (`VIBE-FIX-N0SYS-PHASE1`) already fixed the core engine findings in `graph.py`, `adjudicate.py`, `fixtures/`, and began updating `independent_checks.py` before hitting its turn limit.

## Your Job (Continue from Current State in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase1_work`)
1. Read the full audit verdict at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/AUDIT_N0SYS_PHASE1_VERDICT.md` (all 7 P0, 7 P1, 5 P2 findings).
2. Audit every single one of those 19 items against the current files in `n0sys_phase1_work/`:
   - Verify all 7 P0 fixes (`adjudicate.py`, `graph.py`, `verge_adapter.py`, fixtures) are completely in place and covered by exact unit/regression tests.
   - Finish `independent_checks.py` (including genuine 202-tree enumeration, F5/F7/two-edge verifier checks, zero float / zero bare `assert`s).
   - Finish all remaining P1 and P2 fixes (`mutate_phase0.py`, `mutate_phase1.py` — fix crash-as-kill mutations so every mutation is killed by a genuine semantic assertion/diagnostic, fix substring prose gate if still weak, update `PHASE1_REPORT.md` / `README.md` / `INTERFACE_CONTRACT.md` so claims match the repaired engine 100%).
   - Ensure file permissions are clean (`0644` for regular files, `0755` for executable scripts if any) and zero `/home/`, `/Users/`, em/en dashes (`—`/`–`), internal IDs (`LPI-*`, `SOP-*`, `ASTRA-*`, `OPUS-*`, `K-*`), or `@`-mentions in prose.
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `PHASE1_REPORT.md`, and `INTERFACE_CONTRACT.md` (requiring `0/0`).
4. Regenerate `R4_RECEIPT.json` and `SHA256SUMS.txt` cleanly, then verify under `PYTHONDONTWRITEBYTECODE=1`:
   - `python3 -I -B n0sys/run_r4.py --check --jobs 2`
   - `python3 -I -O -B n0sys/run_r4.py --check --jobs 2`
   - `python3 -I -B -W error n0sys/run_r4.py --check --jobs 2`
   - `sha256sum -c SHA256SUMS.txt` (100% OK)
   - `mutate_phase0.py` and `mutate_phase1.py` (100% semantic kills, 0 survivors, 0 crash-as-kill)
   - `PYCACHE=0`.
5. Write a concise `<=25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/VIBE_FIX_N0SYS_PHASE1_RECEIPT.md` listing:
   - Status of every finding (`P0-1..7`, `P1-1..7`, `P2-1..5`) with exact file:line pointers
   - `run_r4.py --check --jobs 2` 3-mode parity + `SHA256SUMS.txt` digest + mutation kill counts + `apros 0/0` + `PYCACHE=0`.

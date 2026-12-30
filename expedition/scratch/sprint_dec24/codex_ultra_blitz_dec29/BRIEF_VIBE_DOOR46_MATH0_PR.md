# Vibe Flash PR Shipper Brief: Ship Door 46 (202 Exact Rectangular Matrix Multiplication Certificates Across 154 Formats Over F2, Z, Ternary, and Q) to `Foundation-0/math0`

**Model:** `vibe mistral-5-0-flash`. **Zero Gemini tokens.** Follow `apros` (`~/.agents/skills/apros/SKILL.md`, `verify_apros_gate.py --dupes --strict` MUST exit `0` with `0` failures and `0` warnings on PR title, staged PR body, live re-fetched PR body, `README.md`, and `REPORT.md`!).

## Source Directory & Manifest
Source dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door46_fmm_wave2_oblique`
- Read `PR_STAGING.md` and `PR_FILES.txt` first.
- **Stage into:** `studies/exact-fmm-wave2/` in a fresh clone of `Foundation-0/math0` at **`$HOME/.cache/pr_stage/math0-door46`** (NEVER `/tmp`!).
- **EXCLUDE:** `door46_fmm_wave2.tar.gz`, `door46_fmm_wave2.tar.gz.sha256`, `astra_ultra_door46.log`, `vibe_*.log`, `__pycache__`, `.pyc`, any files > 15 MB.
- **Renames for public cleanliness (ZERO internal IDs!):**
  - `DOOR46_FMM_WAVE2_REPORT.md` -> `REPORT.md`
  - `verify_door46_fmm_wave2.py` -> `verify_fmm_wave2.py`
  - Update internal references across `README.md`, `REPORT.md`, `PR_STAGING.md`, `run_r4.sh`, `replay.sh`, `PR_FILES.txt`, and regenerate `SHA256SUMS` cleanly so `sha256sum -c SHA256SUMS` exits `0` with 100% `OK`!
  - Scrub any occurrence of `Door 46`, `door46`, `Door 35`, `door35`, `LPI-`, `SOP-`, `CS-[0-9]`, `Track S`, `KG-`, `[REDACTED_SECRET:unix_home_path]`, or model/vendor/CLI names across `README.md`, `REPORT.md`, `PR_STAGING.md`, `PR_BODY.md`, and script headers (note: you may reference public PR #457 on `Foundation-0/math0` instead of `Door 35`! If `data/door35.csv` is referenced in scripts, either rename it cleanly to `data/pr457_baseline.csv` and update scripts OR keep it clean — whichever guarantees `run_r4.sh` and `verify_fmm_wave2.py` pass R4 3-mode parity cleanly!).

## Verification Required INSIDE the Final Staged Git Clone
1. Run `python3 -I -B verify_fmm_wave2.py`, `python3 -I -O -B verify_fmm_wave2.py`, and `python3 -I -B -W error verify_fmm_wave2.py` — confirm ALL 3 exit `0` with byte-identical stdout! (Also confirm `sh run_r4.sh` exits `0` and refreshes `results/r4.txt` cleanly.)
2. Run `sha256sum -c SHA256SUMS` — MUST exit `0` with 100% `OK`!
3. Check `find . -size +15M` is empty, and check zero `[REDACTED_SECRET:unix_home_path]`, internal IDs (`Door 46`, `Door 35`, `LPI-`, `SOP-`, `CS-[0-9]`, `Track S`, `KG-`), or model/vendor/CLI names in `README.md`, `REPORT.md`, `PR_STAGING.md`, `PR_BODY.md`!
4. Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on PR title, staged PR body, `README.md`, and `REPORT.md` — MUST exit `0` with **`0` failures, `0` warnings**!
   - Key verified facts to state crisply (zero em dashes, zero `@`-mentions, Raz voice):
     - **202 exact bilinear multiplication certificates across 154 rectangular formats** (132 formats outside PR #457's 32 improvements).
     - **244 strict N1 improvements** against all audited public sources after closure: **121** over `F_2`, **27** over `Z`, **33** ternary `{-1, 0, 1}`, and **63** over `Q` (**194** files improve unrestricted rank in at least one domain; 8 improve ternary only).
     - Highlight selected records: `16x18x23` (`F_2 3846 -> 3774`, `Z 3878 -> 3780`, `T 3892 -> 3780`, `Q 3795 -> 3750`), `13x16x20` (`F_2 2513 -> 2452`, `Z/T/Q -> 2490`), `11x13x18` (`F_2/Z/T -> 1567`, `Q 1589 -> 1550`), `11x11x16` (`F_2 1222 -> 1199`, `Z/T 1222 -> 1221`, `Q 1211 -> 1210`), `14x15x16` (`F_2 2027 -> 1969`), `9x11x15` (`Q 948 -> 936`), `8x11x12` (`T 685 -> 684`).
     - No changes to the Lean library (`studies/exact-fmm-wave2/` only).

## Open PR & Cleanup
1. Branch: `feat/exact-fmm-wave2-202-certs` (base `main`).
2. Push branch and open PR on `Foundation-0/math0` via `gh pr create`.
3. Re-fetch live PR title & body via `gh pr view <num> --json title,body` and re-run `verify_apros_gate.py --dupes --strict` on the live body -> `0/0`!
4. Delete `$HOME/.cache/pr_stage/math0-door46` cleanly after live verification.
5. Write `MATH0_DOOR46_FMM_PR_RECEIPT.md` in the current working directory (`door46_fmm_wave2_oblique/`) with PR URL, branch, commit SHA, file count & size, R4 3-mode verification summary, `sha256sum -c` result, `apros 0/0` confirmation, and staging cleanup confirmation.

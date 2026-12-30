# Vibe Flash Rescue + Verify + Critique + quotient-lp-bounds PR Shipper: Door 78 (`CodingTheoryCert.lean` 14 KB + Mixed Covering & Johnson Bounds)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door78_coding_theory_covering_wave2`

## Context (Zero Stranded Work — SOP-14)
An earlier frontier session spent 7.5 minutes writing `CodingTheoryCert.lean` (14 KB), `check_johnson.py`, `check_linear.py`, `check_lean.sh`, `covering/`, and `johnson/` (including a new mixed covering inequality for $K(7,7,2)$ accounting for multiple coverage) before hitting quota.

## Part 1: Audit, Verify & Rescue Only Solid Certified Results
1. Inspect ALL files in the workspace (`CodingTheoryCert.lean`, `check_johnson.py`, `check_linear.py`, `check_lean.sh`, `covering/`, `johnson/`).
2. Run the verification scripts under 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) and check `CodingTheoryCert.lean` under Lean 4.37.1 (`host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900`).
3. Audit every bound honestly (Law 4): verify which bounds are genuinely strictly better (`N1`) than Brouwer/Grassl/Keri/Östergård tables vs `N0` reproductions.
4. Write `DOOR78_CODING_THEORY_COVERING_WAVE2_REPORT.md` + `PINGPONG_CRITIQUE_DOOR78.md` (explicitly connecting to `CLOUD-U16`'s mod-3 residue rows and `Door 69`'s ternary covering `K_3(n, R)` strike!).

## Part 2: Ship Verified PR to `Foundation-0/quotient-lp-bounds` (ONLY if Lean + R4 verification PASS cleanly AND at least one solid verified theorem/improvement exists!)
- If verified cleanly: clone `Foundation-0/quotient-lp-bounds` into `$HOME/.cache/pr_stage/qlp-door78`, stage clean verified files under `studies/mixed-covering-johnson-certificates/`, enforce `apros --dupes --strict 0/0`, verify Lean on exact staged bytes (`--pool lean --min-mem-gib 10`), delete `.lake/` and `lake-manifest.json`, push, open PR, verify live PR `apros 0/0`, delete stage dir, and write `QUOTIENT_LP_DOOR78_PR_RECEIPT.md`.
- If the partial workspace does NOT yet contain a complete verified `N1` improvement, write `QUOTIENT_LP_DOOR78_PR_RECEIPT.md` clearly marking `STATUS: PARTIAL_NO_PR_YET` with exact gap spec for the next Opus 5.6 / post-reset Astra ping-pong round (NEVER ship incomplete/weak work!).

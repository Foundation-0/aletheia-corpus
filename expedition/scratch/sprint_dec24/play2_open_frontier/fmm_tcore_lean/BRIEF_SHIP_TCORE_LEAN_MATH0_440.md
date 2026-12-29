# Ship Commit 2 (`studies/fmm-444-remainder-rank17/lean/`) to `Foundation-0/math0#440`

Ship the audited, `Init`-only Lean 4.37.1 formalization `TcoreRank` as Commit 2 on existing open PR `Foundation-0/math0#440`.

## Inputs
- Source deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/deliverable/`
- Blinded audit (7/7 PASS): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/BLINDED_AUDIT_TCORE_LEAN.md`
- External writing voice/style rules: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (read before editing any README or PR text)
- Gate checker: `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <file>`
- Reference convention (how Commit 2 Lean was shipped on `math0#443`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/oeis_a380592/lean_prime_congruence/NANO_SHIP_A380592_LEAN_RECEIPT.md`

## Hard Rules
1. **EXCLUDE `.lake/` COMPLETELY.** Copy ONLY the 14 files listed in `deliverable/SHA256SUMS` plus `deliverable/SHA256SUMS` itself (15 files total) into `studies/fmm-444-remainder-rank17/lean/`. Verify `test ! -e studies/fmm-444-remainder-rank17/lean/.lake`.
2. **NO `/tmp`:** Clone `Foundation-0/math0` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/ship_work/math0` and put archive extract in `ship_work/archive_check`. Delete `ship_work/` after verification and push.
3. **Git Identity & Trailers:** Commit strictly as `shahid arifuddin <shahid@askaconsult.com>` (`git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit ...`). **ZERO `Co-Authored-By:` trailers.**
4. **External Hygiene & `apros` (`0/0`):** ZERO em dashes (`—`), ZERO internal IDs (`Track S`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, `PLAY1`, `PLAY2`), ZERO host paths (`/home/`, `shahid` in prose/files), ZERO secrets, ZERO `../` broken links, ZERO `__pycache__` or `*.pyc`. Every edited/added README and the live updated PR body MUST pass `verify_apros_gate.py --dupes --strict` with `0` failures and `0` warnings.
5. **Honest Scope:** Keep exact F2 rank 17 / exclusion of 15 and 16 cleanly attributed to the companion SAT/Z3 oracle; Lean unconditionally proves `T444 = TA + TB`, exact SNF rank equivalence `TB <-> Tcore` over Z, F2, and Z[1/2], `R_{Z[1/2]}(Tcore) <= 16`, `R_Z(Tcore) <= 17`, `R_Z(<4,4,4>) <= 49`, and `14 <= R_{F2}(Tcore)` (299 constants, 150 theorems, `[propext, Quot.sound]` only, `leanchecker --fresh TcoreRank` RC=0).

## Step-by-Step Procedure
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `NANO_SHIP_A380592_LEAN_RECEIPT.md`.
2. Inspect PR #440: `gh pr view 440 --repo Foundation-0/math0 --json state,headRefName,baseRefName,title,body`. Confirm `state == "OPEN"`.
3. Clone `https://github.com/Foundation-0/math0.git` (or `gh repo clone Foundation-0/math0`) into `ship_work/math0`, fetch and checkout PR #440's `headRefName`.
4. Confirm `studies/fmm-444-remainder-rank17/lean/` does not exist yet. Copy ONLY the 14 files in `deliverable/SHA256SUMS` plus `deliverable/SHA256SUMS` into `studies/fmm-444-remainder-rank17/lean/`. Verify `(cd studies/fmm-444-remainder-rank17/lean && sha256sum -c SHA256SUMS)` is `14/14 OK` and `.lake` does not exist.
5. Inspect `studies/fmm-444-remainder-rank17/README.md` and `studies/fmm-444-remainder-rank17/SHA256SUMS` (and any study-level manifest/test scripts).
   - Add a concise section to `studies/fmm-444-remainder-rank17/README.md` linking `lean/` (`TcoreRank`, Init-only Lean 4.37.1, 299 constants / 150 theorems, `[propext, Quot.sound]`, `leanchecker --fresh TcoreRank` RC=0) with exact scope matching `lean/README.md`.
   - Run `verify_apros_gate.py --dupes --strict` on BOTH `studies/fmm-444-remainder-rank17/README.md` AND `studies/fmm-444-remainder-rank17/lean/README.md` -> require `0/0`.
   - If `studies/fmm-444-remainder-rank17/SHA256SUMS` exists, check whether it hashes only study files or recursively includes subdirectories; update it consistently (matching how `math0#443` did it!) and confirm `sha256sum -c SHA256SUMS` passes 100% in BOTH `studies/fmm-444-remainder-rank17/` and `studies/fmm-444-remainder-rank17/lean/`.
6. Run a hygiene scan over all staged/changed files: verify zero `.lake`, zero `__pycache__`, zero `*.pyc`, zero `/home/`, zero internal IDs, zero em dashes, zero secrets.
7. Stage and commit cleanly as `shahid arifuddin <shahid@askaconsult.com>` (no `Co-Authored-By`).
8. Verify via `git archive HEAD studies/fmm-444-remainder-rank17 | tar -x -C ship_work/archive_check`:
   - Confirm `sha256sum -c SHA256SUMS` passes 100% in the extracted archive (study root and `lean/`).
   - Confirm `test ! -e ship_work/archive_check/studies/fmm-444-remainder-rank17/lean/.lake`.
9. Push to `origin <headRefName>`.
10. Update the PR #440 description (`gh pr edit 440 --repo Foundation-0/math0 --body-file ...`) to note the added `lean/` formalization cleanly in Raz's voice, then re-fetch the live PR body (`gh pr view 440 --repo Foundation-0/math0 --json body -q .body > ship_work/live_pr_body.md`) and run `verify_apros_gate.py --dupes --strict ship_work/live_pr_body.md` -> require `0/0`.
11. Wait for CI / CodeQL checks on the new Commit 2 SHA (`gh pr checks 440 --repo Foundation-0/math0 --watch` or poll bounded every 15s up to 3 min) and record every check status.
12. Delete `ship_work/` cleanly (`rm -rf ship_work`) once verified.
13. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/SHIP_TCORE_LEAN_RECEIPT.md` (<= 35 lines) summarizing:
    - PR URL, branch, Commit 2 SHA
    - Exact files added/modified (confirming 0 `.lake` files)
    - `SHA256SUMS` staged & `git archive` verification counts
    - `verify_apros_gate.py --dupes --strict` results (study README, `lean/README.md`, live PR #440 body)
    - Live GitHub Actions / CodeQL check statuses on Commit 2 SHA.

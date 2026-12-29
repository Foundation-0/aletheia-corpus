# Ship Commit 2 (`studies/qldpc-p127-and-product-scaling/lean/`) to `Foundation-0/math0#441`

Ship the audited, `Init`-only Lean 4.37.1 formalization `QldpcKunneth` (`12` modules, `1,066` constants, `564` theorems) as Commit 2 on existing open PR `Foundation-0/math0#441`.

## Inputs
- Source deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_kunneth_lean/deliverable/`
- Blinded 7/7 PASS audit: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_kunneth_lean/BLINDED_AUDIT_QLDPC_KUNNETH.md`
- External prose guide: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (read before editing any README or PR text)
- Prose gate checker: `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <file>`
- Reference convention (how Commit 2 Lean was shipped on `math0#440`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/SHIP_TCORE_LEAN_RECEIPT.md`

## Hard Rules
1. **ZERO `.lake/` OR CACHE FILES.** Copy ONLY the 17 files listed in `deliverable/SHA256SUMS` plus `deliverable/SHA256SUMS` itself (18 files total) into `studies/qldpc-p127-and-product-scaling/lean/`. Verify `test ! -e studies/qldpc-p127-and-product-scaling/lean/.lake`.
2. **NO `/tmp`:** Clone `Foundation-0/math0` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_kunneth_lean/ship_work/math0` and extract `git archive` into `ship_work/archive_check`. Delete `ship_work/` after verification and push.
3. **Git Identity & Trailers:** Commit strictly as `shahid arifuddin <shahid@askaconsult.com>` (`git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit ...`). **ZERO `Co-Authored-By:` trailers.**
4. **External Hygiene & `apros` (`0/0`):** ZERO em dashes (`—`), ZERO internal IDs (`Track S`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, `PLAY1`, `PLAY2`), ZERO host paths (`/home/`, `shahid` in prose/files), ZERO secrets, ZERO `../` broken links, ZERO `__pycache__` or `*.pyc`. Every edited/added README and the live updated PR body MUST pass `verify_apros_gate.py --dupes --strict` with `0/0`.
5. **Honest Scope:** Lean proves exact `F_2` CSS orthogonality and logical dimensions (`k = 2 deg gcd(a, b, t^L - 1)` for all `L >= 1`, general SNF/diagonal lifted-product Künneth law `k = 2 sum_{i,j} deg gcd(d_i, e_j, t^L - 1)`, layered `2K` law, refutation of general `k_LP = 2K` at `L=7` and `L=3`, hypergraph product law, and the `P=127` / `[[254,28]]` / `[[126,28]]` / `L=12` / `w6`/`w8` study instances); minimum distances remain proven by the study's companion exact search / SAT scripts, not Lean.

## Step-by-Step Procedure
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `SHIP_TCORE_LEAN_RECEIPT.md`.
2. Inspect PR #441: `gh pr view 441 --repo Foundation-0/math0 --json state,headRefName,baseRefName,title,body`. Confirm `state == "OPEN"`.
3. Clone `Foundation-0/math0` into `ship_work/math0`, fetch and checkout PR #441's `headRefName`.
4. Confirm `studies/qldpc-p127-and-product-scaling/lean/` does not exist. Copy ONLY the 17 files listed in `deliverable/SHA256SUMS` plus `deliverable/SHA256SUMS` into `studies/qldpc-p127-and-product-scaling/lean/`. Verify `(cd studies/qldpc-p127-and-product-scaling/lean && sha256sum -c SHA256SUMS)` is `17/17 OK` and `.lake` does not exist.
5. Inspect `studies/qldpc-p127-and-product-scaling/README.md` and `studies/qldpc-p127-and-product-scaling/SHA256SUMS`:
   - Add a concise section to `studies/qldpc-p127-and-product-scaling/README.md` linking `lean/` (`QldpcKunneth`, Init-only Lean 4.37.1, `12` modules / `1,066` constants / `564` theorems, `[propext, Quot.sound]` only, `leanchecker --fresh QldpcKunneth` RC=0, summarizing the exact theorems + explicit counterexamples to general `k_LP = 2K`, and stating honestly that distances are not formalized in Lean).
   - Run `verify_apros_gate.py --dupes --strict` on BOTH `studies/qldpc-p127-and-product-scaling/README.md` AND `studies/qldpc-p127-and-product-scaling/lean/README.md` -> require `0/0`.
   - Regenerate `studies/qldpc-p127-and-product-scaling/SHA256SUMS` consistently (matching how `math0#440` Commit 2 regenerated study `SHA256SUMS`) and confirm `sha256sum -c SHA256SUMS` passes 100% in BOTH `studies/qldpc-p127-and-product-scaling/` AND `studies/qldpc-p127-and-product-scaling/lean/`.
6. Run a full leak/hygiene scan over all staged/changed files: zero `.lake`, zero `__pycache__`, zero `*.pyc`, zero `/home/`, zero internal IDs, zero em dashes, zero secrets, zero `../`.
7. Stage and commit cleanly as `shahid arifuddin <shahid@askaconsult.com>` (zero `Co-Authored-By`).
8. Verify via `git archive HEAD studies/qldpc-p127-and-product-scaling | tar -x -C ship_work/archive_check`:
   - Confirm `sha256sum -c SHA256SUMS` passes 100% in both the extracted study root and `lean/`.
   - Confirm `test ! -e ship_work/archive_check/studies/qldpc-p127-and-product-scaling/lean/.lake`.
9. Push to `origin <headRefName>`.
10. Update PR #441 body (`gh pr edit 441 --repo Foundation-0/math0 --body-file ...`) to note the added `lean/` formalization cleanly in Raz's voice, then re-fetch the live PR body (`gh pr view 441 --repo Foundation-0/math0 --json body -q .body > ship_work/live_pr_body.md`) and run `verify_apros_gate.py --dupes --strict ship_work/live_pr_body.md` -> require `0/0`.
11. Wait for CI / CodeQL checks on the new Commit 2 SHA (`gh pr checks 441 --repo Foundation-0/math0 --watch` or bounded checks) and record every check status.
12. Delete `ship_work/` cleanly (`rm -rf ship_work`) once verified.
13. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_kunneth_lean/SHIP_QLDPC_KUNNETH_RECEIPT.md` (<= 35 lines) with PR URL, branch, Commit 2 SHA, file counts, staged & `git archive` `SHA256SUMS` counts, `apros --dupes --strict` results (study README, `lean/README.md`, staged & live PR body), and live GitHub Actions / CodeQL statuses.

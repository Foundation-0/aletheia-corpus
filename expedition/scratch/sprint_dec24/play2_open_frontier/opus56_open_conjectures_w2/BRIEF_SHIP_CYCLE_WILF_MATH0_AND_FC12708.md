# Ship Audited `CycleWilf` Study to `Foundation-0/math0` + Comment on `google-deepmind/formal-conjectures#12708`

Ship the audited, `Init`-only Lean 4.37.1 formalization `CycleWilf` (`7` modules, `317` declarations, `159` theorems, `[propext, Quot.sound]` only, `leanchecker --fresh CycleWilf` RC=0 in 35.6s) as a new study PR in `Foundation-0/math0`, and once CI/CodeQL pass, post a concise, Law-4-honest technical comment on `google-deepmind/formal-conjectures#12708` crediting the earlier written answers and linking the live Lean certificate.

## Inputs
- Source deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures_w2/deliverable/`
- Blinded 7/7 PASS audit: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures_w2/BLINDED_AUDIT_CYCLE_WILF.md`
- External prose guide: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (read before drafting any PR body or issue comment!)
- Prose gate checker: `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <file>`

## Hard Rules
1. **NO `.lake/`, `__pycache__/`, `*.pyc`, OR `/tmp`:** Clone `Foundation-0/math0` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures_w2/ship_work/math0`, extract `git archive` into `ship_work/archive_check`, and delete `ship_work/` after verification.
2. **Git Identity & Trailers:** Commit strictly as `shahid arifuddin <shahid@askaconsult.com>` (`git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit ...`). **ZERO `Co-Authored-By:` trailers.**
3. **External Hygiene & `apros` (`0/0`):** ZERO em dashes (`—`), ZERO internal IDs (`Track S`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, `PLAY1`, `PLAY2`), ZERO host paths (`/home/`, `shahid` in prose/files), ZERO secrets, ZERO `../` broken links. Every README, PR body (staged & live), and issue comment (staged & live) MUST pass `verify_apros_gate.py --dupes --strict` with `0/0`.
4. **Honest Credit (CRITICAL):** Explicitly state in BOTH the `Foundation-0/math0` PR and the `google-deepmind/formal-conjectures#12708` comment that this is NOT the first mathematical proof of Question 7.1 — explicitly credit the earlier public written proofs (`Caleshu/math-conjectures`, `blakestone-x/math`, `Matthew-Eucaristo/math-problems`) and state accurately that our contribution is a complete, standalone, `Init`-only Lean 4.37.1 proof (`nontrivial_equivalence`, `cav_plus_rc` for every single cycle `c`, and `nontrivial_every_size` for every `k >= 6`, `[propext, Quot.sound]` only, `leanchecker --fresh CycleWilf` RC=0) plus independent C++ enumeration through `n = 11`.

## Step-by-Step Procedure
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `deliverable/README.md`.
2. First verify no existing PR exists (`gh pr list --repo Foundation-0/math0 --head study/cycle-wilf-nontrivial-equivalence --json number,url,state`). Then fast-clone `Foundation-0/math0` using `git clone --depth 1 --filter=blob:none --sparse --branch main https://github.com/Foundation-0/math0.git ship_work/math0`, run `git -C ship_work/math0 sparse-checkout set studies/cycle-wilf-nontrivial-equivalence`, and create branch `study/cycle-wilf-nontrivial-equivalence` off `main`.
3. Confirm `studies/cycle-wilf-nontrivial-equivalence/` does not exist on `main`. Copy ONLY the 14 files listed in `deliverable/SHA256SUMS` plus `deliverable/SHA256SUMS` itself (15 files total) into `studies/cycle-wilf-nontrivial-equivalence/`.
4. Verify inside `studies/cycle-wilf-nontrivial-equivalence/`:
   - `sha256sum -c SHA256SUMS` is `14/14 OK`.
   - Zero `.lake/`, `__pycache__/`, `*.pyc`, `/home/`, internal IDs, em dashes, secrets, or `../`.
   - Run `python3 -I -B src/check_bijection.py 6` (or check all Python scripts in `studies/cycle-wilf-nontrivial-equivalence/` across `-I -B`, `-I -O -B`, `-I -B -W error` if fast `<= 15s` — delete any `__pycache__` after!).
   - `verify_apros_gate.py --dupes --strict README.md` -> `0/0`.
5. Commit cleanly as `shahid arifuddin <shahid@askaconsult.com>` (zero `Co-Authored-By`).
6. Verify via `git archive HEAD studies/cycle-wilf-nontrivial-equivalence | tar -x -C ship_work/archive_check`:
   - `sha256sum -c SHA256SUMS` is `14/14 OK`, zero `.lake/` / `__pycache__/`.
7. Push branch `study/cycle-wilf-nontrivial-equivalence` to `origin` and open a PR to `Foundation-0/math0` (`main`):
   - Draft PR body in `ship_work/pr_body.md`, pass `verify_apros_gate.py --dupes --strict ship_work/pr_body.md` -> `0/0`.
   - Open PR with `gh pr create --repo Foundation-0/math0 --base main --head study/cycle-wilf-nontrivial-equivalence --title "..." --body-file ship_work/pr_body.md`.
   - Re-fetch live PR body (`gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > ship_work/live_pr_body.md`) and verify `verify_apros_gate.py --dupes --strict ship_work/live_pr_body.md` -> `0/0`.
   - Watch CI/CodeQL checks on the PR (`gh pr checks <PR_NUM> --repo Foundation-0/math0 --watch` or bounded poll) and confirm ALL checks PASS!
8. **ONLY AFTER `Foundation-0/math0` PR IS LIVE & ALL CI CHECKS PASS:**
   - Check `gh issue view 12708 --repo google-deepmind/formal-conjectures --json state,comments` (and check `#12709` if `#12708` is closed or locked; confirm no duplicate comment from `ahrazzle` already exists!).
   - Draft a crisp, humble, high-signal comment in `ship_work/fc12708_comment.md` (12-18 lines max, in Raz's voice per `apros`):
     - Notes that Question 7.1 of arXiv:2612.29990 has an affirmative answer (`σ = (0,2,3,5,1,4)`, `τ = (0,2,5,1,3,4)`, and more generally `1 + c` vs `1 + rc(c)` for any single cycle `c`, yielding nontrivial pairs for every `k >= 6`),
     - Explicitly credits the earlier public written answers (`Caleshu/math-conjectures`, `blakestone-x/math`, `Matthew-Eucaristo/math-problems`),
     - Links our live green `Foundation-0/math0` PR containing the standalone, `Init`-only Lean 4.37.1 proof (`317` declarations, `159` theorems, `[propext, Quot.sound]` only, `leanchecker --fresh` verified) and notes honestly that it uses standalone `Init` definitions matched by inspection to `#12709` (no Mathlib bridge yet) plus C++ brute-force counts matching through `n = 11` (`34,229,403` avoiders).
   - Verify `verify_apros_gate.py --dupes --strict ship_work/fc12708_comment.md` -> `0/0` (zero em dashes, zero internal IDs, zero host paths).
   - Post via `gh issue comment 12708 --repo google-deepmind/formal-conjectures --body-file ship_work/fc12708_comment.md` (and re-fetch the live posted comment via `gh api` -> verify `verify_apros_gate.py --dupes --strict` `0/0`!).
9. Delete `ship_work/` cleanly (`rm -rf ship_work`).
10. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures_w2/SHIP_CYCLE_WILF_RECEIPT.md` (<= 35 lines) recording:
    - `Foundation-0/math0` PR URL, branch, commit SHA, `14/14 SHA256SUMS` (staged & `git archive`), `apros 0/0` (README, staged/live PR body), and live CI/CodeQL check results.
    - `google-deepmind/formal-conjectures#12708` live comment URL and live `apros 0/0` verification.

# Ship `LubellMulticolour` to `Foundation-0/math0` (`studies/lubell-multicolour/`) + Post Prior-Art Correction on `google-deepmind/formal-conjectures#12705`

Ship the double-audited (`VERDICT: PASS`) `LubellMulticolour` deliverable from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/deliverable/`
into **`Foundation-0/math0`** at `studies/lubell-multicolour/` on branch `study/lubell-multicolour`, verify 100% CI green, and THEN post a concise, honest Raz-voice correction comment on `google-deepmind/formal-conjectures#12705` (standing PI approval active; zero internal IDs, `apros --dupes --strict 0/0` mandatory!).

## Strict Rules
- Work ONLY inside task-local `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/ship_work/` (NEVER `/tmp`!).
- Do NOT mutate any file inside the source `deliverable/` directory!
- Commit author MUST be `shahid arifuddin <shahid@askaconsult.com>` with ZERO `Co-Authored-By` trailers in commits, PR bodies, or comments.
- ZERO internal IDs (`LPI-`, `Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `sprint_dec24`, `play2_open_frontier`), ZERO host paths (`/home/`, `shahid`), ZERO em dashes!

## Exact Steps
1. Verify source `deliverable/` before copying:
   - `cd .../deliverable && sha256sum -c SHA256SUMS` -> confirm `22/22 OK`, `0` strays, `SHA256SUMS` digest `dbb514791a4ff8451bf6af0fc8d23b0a8d8bbe06a29ebc87ffc25bef8f1908d8`.
2. Sparse-clone `Foundation-0/math0` into `ship_work/math0/`:
   - `git clone --depth 1 --filter=blob:none --sparse --branch main https://github.com/Foundation-0/math0.git ship_work/math0`
   - `cd ship_work/math0 && git sparse-checkout set studies/lubell-multicolour`
   - `git checkout -b study/lubell-multicolour`
   - Copy ALL 23 files (`22` payload files + `SHA256SUMS`) from `deliverable/` into `studies/lubell-multicolour/`.
   - Confirm `cd studies/lubell-multicolour && sha256sum -c SHA256SUMS` (`22/22 OK`, `0` strays, `0` `.lake/`, `0` `__pycache__`/`.pyc`, `0` binary blobs, `0` leak hits across all 23 files).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict studies/lubell-multicolour/README.md` -> confirm `0/0`.
   - Run `PYTHONDONTWRITEBYTECODE=1` R4 3-mode check on `studies/lubell-multicolour/verify/check_multicolour.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (identical output, `RC=0`, `0` `__pycache__`).
3. Commit ONLY `studies/lubell-multicolour/`:
   - `git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit -m "Add LubellMulticolour: sharp k-colour Lubell bounds and n=6 sporadic exception in Init-only Lean 4.37.1"`
   - Confirm `git log -1` shows exact author and zero `Co-Authored-By`.
4. Verify clean archive integrity:
   - Extract `git archive HEAD -- studies/lubell-multicolour` into `ship_work/_archive_check/`, run `sha256sum -c SHA256SUMS` (`22/22 OK`, `0` strays, digest `dbb514791a4ff8451bf6af0fc8d23b0a8d8bbe06a29ebc87ffc25bef8f1908d8`), then remove `ship_work/_archive_check/`.
5. Push branch `study/lubell-multicolour` to `origin`.
6. Draft sharp, honest Raz-voice PR body in `ship_work/pr_body.md` summarizing:
   - Explicit Law-4 accounting: Conjecture 1.5 ($k = 1$) of `arXiv:2612.37543` is already publicly proved (`Matthew-Eucaristo`, `Infinilux`, `isitsolved/lean-receipts`, and `Foundation-0/math0#439`, with `LyLyTM/lubellposet-lab` finite computations); this PR builds on the verified `LubellRigidity` base to prove the complete multi-colour ($k$-family, $k \ge 1$) classification for every $n \ge 4$:
     - `main_value` ($2 \le k \le n - 3$ or $k = 2, n = 4$): $k + 2/\binom{n}{2}$
     - `near_value` ($k = n - 2$, $n \ge 5, n \ne 6$): $k + 1/\binom{n}{2}$
     - `six_value` ($n = 6, k = 4$): sporadic exception $4 + 2/\binom{6}{3} = 41/10$
     - `full_value` ($k \ge n - 1, n \ge 2$): $n - 1$
     - `heavy_colour`, `multicolour_equality`, `anti_gap`, `pair_gap`
   - Honest limits (`Splits 0 F` uninhabited via `Fin k`, weight-1 classes unclassified, `k = n - 2` equality cases unclassified for $n \ge 5$, exhaustive search covers $n = 4, 5$ through $k = n - 1$).
   - Exact verification receipts (`85` new theorems / `1,618` lines on `168` base theorems, `lake build --wfail RC=0`, `leanchecker --fresh RC=0`, `[propext, Quot.sound]` only, zero Mathlib/choice, `22/22 SHA256SUMS OK`).
   - Run `verify_apros_gate.py --dupes --strict ship_work/pr_body.md` -> MUST be `0/0`!
7. Open PR:
   - `gh pr create --repo Foundation-0/math0 --base main --head study/lubell-multicolour --title "LubellMulticolour: sharp k-colour Lubell bounds and n=6 sporadic exception in Init-only Lean 4.37.1" --body-file ship_work/pr_body.md`
8. Fetch live PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > ship_work/live_pr_body.md` and run `verify_apros_gate.py --dupes --strict ship_work/live_pr_body.md` -> MUST be `0/0`.
9. Watch ALL CI checks via `gh pr checks <PR_NUM> --repo Foundation-0/math0 --watch` and confirm 100% SUCCESS!
10. **ONLY AFTER `Foundation-0/math0` PR IS LIVE & 100% CI GREEN:**
    - Draft a brief, polite, factual Raz-voice comment in `ship_work/fc_comment.md` for `google-deepmind/formal-conjectures#12705`:
      - Correct our earlier comment's prior-art list to explicitly credit `isitsolved/lean-receipts` (which also contains a Lean + Mathlib formal proof of Conjecture 1.5, alongside `Matthew-Eucaristo/math-problems`, `Infinilux/xiaoti-kuangzuo`, `LyLyTM/lubellposet-lab`'s finite computations, and `Foundation-0/math0#439`).
      - Briefly share the new $k$-colour generalization (`Foundation-0/math0#<PR_NUM>`, `Init`-only Lean 4.37.1) giving the exact maximum Lubell weight of a union of $k \ge 1$ legal families for all $n \ge 4$, including the sporadic $n = 6, k = 4$ exception $4 + 2/\binom{6}{3} = 41/10$ (vs $k + 1/\binom{n}{2}$ for $k = n - 2, n \ne 6$).
    - Run `verify_apros_gate.py --dupes --strict ship_work/fc_comment.md` -> MUST be `0/0`! Confirm zero host paths, zero internal IDs, zero em dashes.
    - Post comment via `gh pr comment 12705 --repo google-deepmind/formal-conjectures --body-file ship_work/fc_comment.md` (note `#12705` is a PR! Use `gh pr comment` or `gh issue comment` cleanly and capture the returned comment URL!).
    - Fetch the posted live comment via `gh api` into `ship_work/live_fc_comment.md` and run `verify_apros_gate.py --dupes --strict ship_work/live_fc_comment.md` -> MUST be `0/0`!
11. Delete `ship_work/` completely and confirm absent; re-verify source `deliverable/` `22/22 SHA256SUMS OK`.
12. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/SHIP_LUBELL_MULTICOLOUR_MATH0_PR_RECEIPT.md` (`<= 22` lines) with `math0` PR URL, head SHA, author check, CI count/status, `SHA256SUMS` counts & digest, R4 check, `0` leaks, `formal-conjectures#12705` comment URL, `apros 0/0` across all 5 texts (README, draft/live PR body, draft/live `#12705` comment), and `ship_work/` deletion confirmation.

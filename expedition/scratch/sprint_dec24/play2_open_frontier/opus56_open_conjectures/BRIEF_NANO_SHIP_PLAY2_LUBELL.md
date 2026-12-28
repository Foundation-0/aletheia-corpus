# Nano Ship — Sharp Lubell Forbidden-Triple Rigidity (`Foundation-0/math0` PR + Approved `formal-conjectures#12705` Technical Note)

You are shipping a blinded-audit-PASSED (`R1=0`, `R2=0`, 7/7 gates PASS) Lean 4.37.1 package to `Foundation-0/math0` and posting ONE concise, `CONTRIBUTING.md`-compliant technical comment on `google-deepmind/formal-conjectures#12705` (PI-approved Wave 2 3rd-party contribution).

**CRITICAL EXECUTION RULES:**
- NEVER call `self.wait`; run synchronous bash commands only.
- Do NOT use `/tmp` for git clones (`/tmp` has a tight per-user quota). Use `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/ship_work/` and delete `ship_work/` cleanly when done!
- Git author MUST be `shahid arifuddin <shahid@askaconsult.com>`. ZERO `Co-Authored-By` trailers.
- NEVER modify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/deliverable/` in place.

## Step 1 — Ship `studies/lubell-forbidden-triple-rigidity/` to `Foundation-0/math0`
1. Shallow-clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) into `ship_work/math0` (use `gh repo clone Foundation-0/math0 ship_work/math0 -- --depth 1`).
2. Check if any open PR on `Foundation-0/math0` already touches `studies/lubell-forbidden-triple-rigidity/` (`gh pr list -R Foundation-0/math0 --state open --limit 30`). Confirm zero collision.
3. Create branch `study/lubell-forbidden-triple-rigidity` from `main`.
4. Copy `deliverable/` into `ship_work/math0/studies/lubell-forbidden-triple-rigidity/`:
   - Check `deliverable/PR_BODY.md`: use `deliverable/PR_BODY.md` as the GitHub PR body (`--body-file`). If `PR_BODY.md` is listed in `deliverable/SHA256SUMS`, either omit `PR_BODY.md` from `studies/lubell-forbidden-triple-rigidity/` and regenerate `SHA256SUMS` cleanly over the remaining committed files, OR keep `deliverable/` exact (whichever keeps `sha256sum -c SHA256SUMS` 100% OK and matches `studies/fmm-integrality-rigidity/` on `math0` — omit `PR_BODY.md` from git tree and regenerate `SHA256SUMS` if `fmm-integrality-rigidity/` omitted `PR_BODY.md`).
5. Run final pre-push checks inside `ship_work/math0/studies/lubell-forbidden-triple-rigidity/`:
   - `sha256sum -c SHA256SUMS` -> 100% OK.
   - Verify zero `.lake/`, zero `__pycache__`, zero `.pyc`, zero `/home/`, zero `shahid` in file contents, zero em dashes (`—`), zero internal IDs (`Track S`, `EXP-Q`, `SOP-`, `LPI-`, `CS-`, `PLAY2`, `OPUS`, `ASTRA`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on `README.md` and `deliverable/PR_BODY.md` -> must be `0/0`.
6. Commit with `git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit -m "study: add Init-only Lean 4.37.1 proof of Sharp Lubell forbidden-triple rigidity"` (ZERO `Co-Authored-By`!).
7. Push branch `study/lubell-forbidden-triple-rigidity` to `origin` and open PR on `Foundation-0/math0` via `gh pr create --repo Foundation-0/math0 --base main --head study/lubell-forbidden-triple-rigidity --title "Study: Init-only Lean 4.37.1 proof of Sharp Lubell forbidden-triple rigidity" --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/deliverable/PR_BODY.md`.
8. Poll `gh pr checks <PR_NUM> -R Foundation-0/math0` (every 20s up to 6 minutes, synchronous `sleep 20` inside a single short shell loop) until all CI / CodeQL checks complete and report exact check statuses!

## Step 2 — Approved Wave 2 3rd-Party Technical Comment on `google-deepmind/formal-conjectures#12705`
Per the blinded audit (`3RD_PARTY_CANDIDATE_VERDICT: NEEDS_FIX`), do **NOT** submit `Bridge.lean` as a repo PR file to `google-deepmind/formal-conjectures` (`CONTRIBUTING.md` bars proofs `> 50` lines and solved arXiv problems in `FormalConjectures/Arxiv`).
Instead, once Step 1's `Foundation-0/math0` PR is **LIVE** with its exact URL:
1. Check existing comments on `google-deepmind/formal-conjectures` PR `#12705` and issue `#12704` (`gh api repos/google-deepmind/formal-conjectures/issues/12705/comments` and `issues/12704/comments`) to verify zero prior duplicate comments from us and see current conversation context.
2. Draft ONE concise, collegial, plain-English technical comment in `ship_work/fc_comment.md` (strictly ZERO em dashes, ZERO internal IDs, ZERO host paths, ZERO hype/marketing fluff) that:
   - Credits the three existing public proofs of Conjecture 1.5 of arXiv:2612.37543 (`Matthew-Eucaristo/math-problems`, `Infinilux/xiaoti-kuangzuo`, and `LyLyTM/lubellposet-lab` exact census),
   - Shares the live link to our `Foundation-0/math0` PR containing the complete 186-theorem `Init`-only Lean 4.37.1 proof (`lake build --wfail` and `leanchecker --fresh` clean, only `propext` and `Quot.sound`, no `sorry` or `Classical.choice`), including the full above-one classification (`weight > 1 <-> F_M`, `2 <= |M| <= n - 2`) and the exact second value `1 + 1/C(n, 3)` for all `n >= 6`,
   - Notes respectfully that we are sharing this link rather than opening a proof PR here because `CONTRIBUTING.md` asks that proofs longer than 25-50 lines live in external repositories (and notes that solved arXiv problems may fall outside `FormalConjectures/Arxiv`), and offers a lightweight Mathlib bridge snippet if maintainers want to link it via `formal_proof`.
3. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict ship_work/fc_comment.md` — MUST pass `0/0` (fix any violation and re-run until `0/0`!).
4. Post the comment ONCE on `google-deepmind/formal-conjectures#12705` via `gh issue comment 12705 -R google-deepmind/formal-conjectures --body-file ship_work/fc_comment.md` and record the exact live comment URL!

## Step 3 — Cleanup & Receipt
1. Delete `ship_work/` completely (`rm -rf ship_work`).
2. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (add/update the `formal-conjectures#12705` row as LIVE with exact comment URL + `Foundation-0/math0` PR URL).
3. Write a concise receipt (`<= 35` lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/NANO_SHIP_PLAY2_LUBELL_RECEIPT.md`
   including exact `Foundation-0/math0` PR URL, commit SHA, CI/CodeQL check summary, and exact `google-deepmind/formal-conjectures#12705` comment URL.

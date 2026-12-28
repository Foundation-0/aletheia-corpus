# Nano Ship — Exact QLDPC `P=127` (`25 <= d <= 32`) & Product Scaling Study (`Foundation-0/math0`)

You are shipping a blinded-audited (`PASS_WITH_CAVEATS`, 29/29 `SHA256SUMS`, zero leaks, zero internal IDs) QLDPC study to `Foundation-0/math0` at `studies/qldpc-p127-and-product-scaling/`.

**CRITICAL EXECUTION RULES:**
- NEVER call `self.wait`; run synchronous bash commands only.
- Do NOT use `/tmp` for git clones (`/tmp` has a tight per-user quota). Use `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/ship_work/` and delete `ship_work/` cleanly when done!
- Git author MUST be `shahid arifuddin <shahid@askaconsult.com>`. ZERO `Co-Authored-By` trailers.
- NEVER modify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/deliverable/` in place.

## Steps
1. Shallow-clone `Foundation-0/math0` (`gh repo clone Foundation-0/math0 ship_work/math0 -- --depth 1`).
2. Confirm no open PR touches `studies/qldpc-p127-and-product-scaling/` (`gh pr list -R Foundation-0/math0 --state open --limit 30`).
3. Create branch `study/qldpc-p127-and-product-scaling` from `main`.
4. Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/deliverable/` to `ship_work/math0/studies/qldpc-p127-and-product-scaling/`.
5. Check EVERY `.md` file inside `ship_work/math0/studies/qldpc-p127-and-product-scaling/` with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict`:
   - If any `.md` file has an apros warning/failure (remember the blinded audit noted `verify_apros_gate.py` had not been run yet!), fix ONLY the prose/formatting issues in the copied `ship_work/math0/studies/qldpc-p127-and-product-scaling/` files (ZERO changes to code/data!), re-run `verify_apros_gate.py --dupes --strict` until `0/0`, and regenerate `SHA256SUMS` cleanly!
   - Also omit `PR_BODY.md` from the git tree if present (matching `math0#438` and `#439`) and regenerate `SHA256SUMS` cleanly.
6. Draft (or verify existing) `ship_work/pr_body.md` summarizing cleanly & honestly:
   - Exact `P=127` (`[[1270, 254]]`, `w=8`) bounds: exact branch-and-bound exclusion through weight `24` (`6.02B` Z + `6.12B` X visits) and explicit non-trivial weight-32 logical witnesses (`rank 508 -> 509`), establishing `25 <= d_X = d_Z <= 32` (`kd^2/n in [125, 204.8]`, fits `n <= 1600`).
   - Exact analysis of why hypergraph product (`HGP`) `kd^2/n` scales linearly with `n` (`[[1344800, 3362, 300]]` `w=8` `kd^2/n = 225` and `[[1344800, 3200, 280]]` `w=6` `kd^2/n = 186.56` are extensive asymptotics, NOT finite-`n <= 1600` replacements!) and why cyclic lifted-product quotients obey `k_LP = 2K` (`142/142` checked, scoring `<= 47.0` for `n <= 1600`).
   - **Honest audit caveats (REQUIRED):** Explicitly note that the independent audit verified `p127` matrices, ranks, weight-32 logicals, factor `H` algebra, and `p61` SAT control (`28,141,764` visits) bit-exact and found zero bugs in `exclude.cpp`, while the full 6.0B/6.1B-visit `P=127` exclusion and 1.60B/222M classical orbit enumerations were verified via replay logs rather than re-executed from scratch inside the audit window.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict ship_work/pr_body.md` -> MUST pass `0/0`!
7. Run final pre-push checks inside `ship_work/math0/studies/qldpc-p127-and-product-scaling/`:
   - `sha256sum -c SHA256SUMS` -> 100% OK.
   - Verify zero `__pycache__`, `.pyc`, `/home/`, `shahid`, em dashes, or internal IDs (`Track S`, `EXP-Q`, `SOP-`, `LPI-`, `CS-`, `PLAY2`, `ASTRA`, `OPUS`).
8. Commit (`git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit -m "study: add exact P=127 QLDPC bounds and product scaling analysis"`, ZERO `Co-Authored-By`), push branch `study/qldpc-p127-and-product-scaling`, and open PR on `Foundation-0/math0`:
   `gh pr create --repo Foundation-0/math0 --base main --head study/qldpc-p127-and-product-scaling --title "Study: exact P=127 QLDPC distance bounds and product scaling analysis" --body-file ship_work/pr_body.md`
9. Wait for CI + CodeQL checks (`gh pr checks <PR_NUM> -R Foundation-0/math0` in a synchronous loop up to 5 min) and confirm ALL pass!
10. Delete `ship_work/` completely (`rm -rf ship_work`).
11. Write a concise receipt (`<= 30` lines) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/NANO_SHIP_PLAY2_QLDPC_RECEIPT.md`
    with exact PR URL, commit SHA, `SHA256SUMS` count, `apros 0/0`, and CI/CodeQL check results.

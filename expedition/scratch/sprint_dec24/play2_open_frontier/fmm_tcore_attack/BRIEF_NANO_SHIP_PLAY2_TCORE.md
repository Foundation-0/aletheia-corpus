# Nano Ship — Exact Rank 17 of the Fixed 4x4 Multiplication Remainder (`Foundation-0/math0`)

You are shipping a blinded-audit-PASSED (`R1=0`, `R2=0`, 7/7 gates PASS) package to `Foundation-0/math0` at `studies/fmm-444-remainder-rank17/`.

**CRITICAL EXECUTION RULES:**
- NEVER call `self.wait`; run synchronous bash commands only.
- Do NOT use `/tmp` for git clones (`/tmp` has a tight per-user quota). Use `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/ship_work/` and delete `ship_work/` cleanly when done!
- Git author MUST be `shahid arifuddin <shahid@askaconsult.com>`. ZERO `Co-Authored-By` trailers.
- NEVER modify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/deliverable/` in place.

## Steps
1. Shallow-clone `Foundation-0/math0` (`gh repo clone Foundation-0/math0 ship_work/math0 -- --depth 1`).
2. Confirm no open PR touches `studies/fmm-444-remainder-rank17/` (`gh pr list -R Foundation-0/math0 --state open --limit 30`).
3. Create branch `study/fmm-444-remainder-rank17` from `main`.
4. Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/deliverable/` to `ship_work/math0/studies/fmm-444-remainder-rank17/`.
5. Check whether `deliverable/` has a `PR_BODY.md`. If so, use it as `--body-file` and omit `PR_BODY.md` from the committed study folder (regenerating `SHA256SUMS` over the remaining files if it was listed). If there is no `PR_BODY.md`, draft a concise, plain-English PR body in `ship_work/pr_body.md` summarizing the exact verified result (`R_{Z[1/2]}(T_core) <= 16 < 17 = R_{F_2}(T_core) = R_Z(T_core)`, fixed-32 minimum integer length `= 49` for 4x4 multiplication, SNF `(1^8, 0^8)`, exhaustive 255-contraction / 357-orbit / 30-support `F_2` proof, exact 17-product integer witness `data/integer17.txt`, 18-product ternary witness, absolutely irreducible octic slice determinants, honest note that unrestricted 4x4 integer rank remains open, linking companion PR `Foundation-0/math0#438`).
6. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on `studies/fmm-444-remainder-rank17/README.md`, `RESULTS.md`, and the PR body file -> MUST pass `0/0` (fix PR body if needed, never touch audited deliverable files except regenerating `SHA256SUMS` if `PR_BODY.md` is omitted).
7. Run final pre-push checks inside `ship_work/math0/studies/fmm-444-remainder-rank17/`:
   - `sha256sum -c SHA256SUMS` -> 100% OK.
   - Verify zero `__pycache__`, `.pyc`, `/home/`, `shahid`, em dashes, or internal IDs (`Track S`, `EXP-Q`, `SOP-`, `LPI-`, `CS-`, `PLAY2`, `ASTRA`, `OPUS`).
8. Commit (`git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit -m "study: exact rank 17 of the fixed 4x4 multiplication remainder"`, ZERO `Co-Authored-By`), push branch `study/fmm-444-remainder-rank17`, and open PR on `Foundation-0/math0`:
   `gh pr create --repo Foundation-0/math0 --base main --head study/fmm-444-remainder-rank17 --title "Study: exact binary and integer rank 17 of the fixed 4x4 multiplication remainder" --body-file <pr_body_path>`
9. Wait for CI + CodeQL checks (`gh pr checks <PR_NUM> -R Foundation-0/math0` in a synchronous loop up to 5 min) and confirm ALL pass!
10. Delete `ship_work/` completely (`rm -rf ship_work`).
11. Write a concise receipt (`<= 30` lines) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/NANO_SHIP_PLAY2_TCORE_RECEIPT.md`
    with exact PR URL, commit SHA, `SHA256SUMS` count, `apros 0/0`, and CI/CodeQL check results.

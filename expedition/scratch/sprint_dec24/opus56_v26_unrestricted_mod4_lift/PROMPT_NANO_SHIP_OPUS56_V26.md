# Ship PR #99 to `Foundation-0/math0`: `studies/unrestricted-mod4-tensor-lifting/`

Ship the verified, blinded-audited (`7/7 PASS`) deliverable from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift/deliverable`
as a clean Pull Request to `Foundation-0/math0` under `studies/unrestricted-mod4-tensor-lifting/`.

Write your shipping receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift/NANO_SHIP_OPUS56_V26_RECEIPT.md`

## Mandatory Skills & Rules
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before drafting the PR title, PR body, or editing any markdown.
- Zero em dashes, zero internal IDs (`OPUS56`, `V26`, `LPI-*`, `SOP-*`, `Track S*`, `AUDIT-*`, `CLOUD*`, `LOCAL4*`), zero model/vendor/CLI names, zero `/home/<user>` paths, zero `Co-Authored-By` trailers.
- Git author MUST be `shahid arifuddin <shahid@askaconsult.com>`.
- Footer rule: include `> Automated posting by agentic team with human oversight.` ONCE at the bottom of the PR body.

## Exact Execution Steps
1. **Fresh Clone into `/tmp/math0_pr99_mod4_lift`:**
   - Clone `Foundation-0/math0` shallow (`gh repo clone Foundation-0/math0 /tmp/math0_pr99_mod4_lift -- --depth 1` or `git clone`), checkout a clean branch `study/unrestricted-mod4-tensor-lifting` from `origin/main`.
2. **Copy Deliverable & Apply the 2 Tiny Defensive CodeQL Fixes in PR Copy ONLY (do NOT alter the scratch source!):**
   - Copy all 53 files from `deliverable/` into `/tmp/math0_pr99_mod4_lift/studies/unrestricted-mod4-tensor-lifting/`.
   - Keep `lean/lean-toolchain` at `leanprover/lean4:v4.37.1` (matches `math0#421-#424`!).
   - Apply the 2 defensive unsigned `size_t` casts recommended in `AUDIT_FLASH_OPUS56_V26_VERDICT.md`:
     - `src/lift.cpp` line 113 (`Elim::top`): `return static_cast<int>(static_cast<std::size_t>(w) * 64u + 63u - static_cast<unsigned>(__builtin_clzll(v[w])));`
     - `src/lift.cpp` line 324 (scan `top` lambda): same defensive `static_cast<std::size_t>(w) * 64u` fix.
   - Compile `src/lift.cpp` and `src/verify_cert.cpp` with `g++ -O3 -std=c++20 -Wall -Wextra -Werror` (and delete the temp binaries in `/tmp/`!) to confirm zero warnings/errors.
   - Regenerate `SHA256SUMS` inside `studies/unrestricted-mod4-tensor-lifting/` and verify `sha256sum -c SHA256SUMS` passes 100% (`53/53 OK`)!
   - Also check `studies/README.md` or root `README.md` in `Foundation-0/math0` to see how recent studies (`studies/ramsey-and-mod4-lifting-bounds/`, `studies/pair-deleted-4x10-noncofactor-obstruction/`) are indexed; add a crisp 1-line index entry if `studies/README.md` lists studies (follow exact existing style and run `verify_apros_gate.py` on any edited markdown!).
3. **Verify `git archive` Purity & `apros` Gate:**
   - Ensure zero `.lake/`, zero `__pycache__/`, zero `.o`/binaries in `git status` and `git archive HEAD`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `studies/unrestricted-mod4-tensor-lifting/README.md` AND the drafted PR body file (`/tmp/pr99_body.md`) — MUST be `0 failures, 0 warnings`!
4. **Commit, Push, Open PR, Wait for ALL CI + CodeQL Checks GREEN, and Verify Live Read-Back:**
   - Commit with `git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit ...` (no `Co-Authored-By`).
   - Push branch and open PR with `gh pr create --repo Foundation-0/math0 --base main ...`.
   - Poll `gh pr checks <PR_NUM> --repo Foundation-0/math0` cleanly (bounded loop, sleep 20s, max 20 iterations) until ALL CI + CodeQL checks complete. If ANY check fails (including CodeQL), diagnose, fix cleanly in the branch, re-verify `SHA256SUMS` & `apros`, push, and re-verify ALL GREEN!
   - Read back the live PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body` and run `verify_apros_gate.py --dupes --strict` on the live body -> MUST be `0/0`!
5. **Cleanup & Write Receipt:**
   - Remove `/tmp/math0_pr99_mod4_lift` and `/tmp/pr99_body.md` after PR is 100% GREEN.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift/NANO_SHIP_OPUS56_V26_RECEIPT.md` with: PR URL, PR number, commit SHA, `git archive` file count, `SHA256SUMS` count, live `apros` `0/0`, and exact `gh pr checks` table showing every check GREEN.

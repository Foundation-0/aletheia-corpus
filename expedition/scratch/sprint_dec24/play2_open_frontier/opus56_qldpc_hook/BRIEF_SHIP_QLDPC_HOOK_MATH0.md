# Ship `QldpcHook` (`Init`-Only Lean 4.37.1, 629 Theorems / 394 Fresh) to `Foundation-0/math0`

Source deliverable (100% verified, blinded audit `PASS`):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable/`
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `deliverable/README.md` (for exact verified numbers/claims).

## HARD SHIPPING INVARIANTS
1. **Task-Local Clone Only (NEVER `/tmp`):**
   - Use `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/ship_work/math0` (`rm -rf` cleanly on start and on finish).
   - Clone with `git clone --depth 1 --filter=blob:none --sparse --branch main https://github.com/Foundation-0/math0.git ship_work/math0`.
   - Check `git ls-tree --name-only HEAD studies/` (or `gh api repos/Foundation-0/math0/contents/studies --jq '.[].name'`) to confirm `studies/qldpc-hook-cohomology` does not already exist and check open PRs (`gh pr list -R Foundation-0/math0`) for no duplicate.
   - Create branch `study/qldpc-hook-cohomology`.
2. **Exact Payload Parity (ZERO Edits to Audited Payload!):**
   - Copy ALL files from `deliverable/` (31 payload files + `SHA256SUMS` = 32 files; confirm ZERO `.lake/`, ZERO `__pycache__/`, ZERO symlinks, ZERO strays) into `studies/qldpc-hook-cohomology/`.
   - Run `(cd studies/qldpc-hook-cohomology && sha256sum -c --strict SHA256SUMS)` -> MUST exit `0` (`31/31 OK`).
3. **Commit Hygiene:**
   - Configure repo-local git author: `git config user.name "shahid arifuddin"` and `git config user.email "shahid@askaconsult.com"`.
   - Commit cleanly with ZERO `Co-Authored-By`, ZERO internal IDs (`Track S*`/`EXP-Q*`/`LPI-*`/`SOP-*`/`AUDIT-*`), ZERO host paths, ZERO em dashes.
   - Verify via `git archive HEAD -- studies/qldpc-hook-cohomology/ | tar -x -C <verify_dir>` that all 32 archived files match `deliverable/` byte-for-byte (`sha256sum -c --strict SHA256SUMS` `31/31 OK` + `SHA256SUMS` hash identical).
4. **PR Body & `apros` Gate:**
   - Draft concise PR body to `ship_work/pr_body.md` in Raz's voice summarizing: exact theorem counts (`629` theorems / `394` fresh outside `Base` across `25` modules, `Init`-only Lean 4.37.1, axioms `[propext, Quot.sound]` only, `0` `sorry`/`admit`/`axiom`/`native_decide`), exact generalized bicycle depth formula `m + n + (m * n mod 2) ≤ D`, matching-sector hook distance bound `d ≤ ⌊w/2⌋ · F.length`, `Z_4` repeated-product depth-6 collision, and `search/hook_oracle.py` verification (`0` failures across all 3 R4 modes).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict ship_work/pr_body.md` -> MUST exit `0` (`0` failures, `0` warnings). Confirm 0 host paths, 0 usernames, 0 internal IDs, 0 em dashes.
5. **Push, Open PR, Verify CI & Clean Up:**
   - Push `study/qldpc-hook-cohomology` to `origin` (`git push -u origin study/qldpc-hook-cohomology`).
   - Open PR on `Foundation-0/math0` against `main` via `gh pr create --repo Foundation-0/math0 --base main --head study/qldpc-hook-cohomology --title "..." --body-file ship_work/pr_body.md`.
   - Verify live PR body (`gh pr view <num> -R Foundation-0/math0 --json body,headRefOid,url`) passes `verify_apros_gate.py --dupes --strict` (`0/0`) and matches commit SHA.
   - Watch/check CI status (`gh pr checks <num> -R Foundation-0/math0 --watch` or bounded check until CI completes or reports status).
   - Delete `ship_work/` cleanly (`rm -rf ship_work`).

Write a concise receipt (`<= 25 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/SHIP_QLDPC_HOOK_RECEIPT.md` with PR URL, PR number, commit SHA, `git archive HEAD` parity (`32/32`), live PR body `apros 0/0`, CI check results, and `ship_work/` deletion confirmation.

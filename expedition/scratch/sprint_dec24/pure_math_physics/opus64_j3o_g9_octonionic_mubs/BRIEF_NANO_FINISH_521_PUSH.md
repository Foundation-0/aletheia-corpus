# Task: Fix README Scale Sentence, Push Verified `Foundation-0/math0#521` Fix + Consolidated Canon Pass

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` before editing `README.md` or drafting the PR comment.

## Part 1 — Surgical Fix, Commit, Push & Live Comment for `Foundation-0/math0#521` (DO NOT re-run slow 217-mutant suite!)
The staged repo is at `$HOME/.cache/pr_stage/math0_521_norm_fix` on branch `study/j3o-g9-octonionic-mubs`.
All math/verifier/R4/mutation checks inside `studies/j3o-g9-octonionic-mubs/` are ALREADY completed and verified (`116/116` checks passed, `R4_PARITY.json` OK). Only ONE prose bug in `README.md` must be fixed before committing:
1. Check `studies/j3o-g9-octonionic-mubs/README.md` lines 24–38 and verify the exact function name (`G8x64` vs `G8x128`) in `verify_j3o_g9_mubs.py` (grep `def G8x` in `verify_j3o_g9_mubs.py`).
2. Fix line 35 of `studies/j3o-g9-octonionic-mubs/README.md`, which currently says the backwards phrase `"So the McCrimmon vector is one half larger and its squared norm one quarter larger than the standard one... (G_9 also halves in the standard scale)"`. Replace that paragraph cleanly (in `apros` prose, zero em/en dashes) so it states accurately:
   - McCrimmon's `G_8 = 2*grad_C Q_8` is twice the standard `grad_C Q_8` vector and its squared norm is four times larger (`32/81` vs `8/81`; equivalently, the standard vector is half the McCrimmon vector and its squared norm is one quarter as large).
   - Also make sure line 26 names the actual verifier helper accurately (`G8x64` or `G8x128`, matching `verify_j3o_g9_mubs.py`!).
   - State accurately that `G_9` is already in McCrimmon's textbook convention (conversion factor 1 with textbook `G_9`, while replacing `{x,y}` by `X o Y` in the underlying `H_8` slot scales `G_8` by `1/2`), and that the proved `sup|Q_8| = 4/27` and the 13 frames are scale-independent.
3. Update `README.md`'s hash line inside `studies/j3o-g9-octonionic-mubs/SHA256SUMS.txt` (do NOT modify any `.py` file or re-run the slow mutant suite!). Confirm `sha256sum -c SHA256SUMS.txt` exits `0` (`10/10 OK`), and check whether `R4_PARITY.json` references `README.md`'s hash (if it does NOT, do not touch `R4_PARITY.json`; if it does, report it and run ONLY `python3 -I -B run_r4.py --check` if fast, never re-running mutations).
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict studies/j3o-g9-octonionic-mubs/README.md` (`0/0` required!). Also `rg -i` across modified files for any leaked internal IDs, `[REDACTED_SECRET:unix_home_path]`, model/vendor/CLI names (must be `0` hits).
5. Confirm `git status -s` shows ONLY modified files inside `studies/j3o-g9-octonionic-mubs/` (zero untracked files, zero `__pycache__`). Inspect `mutation_report.json` summary (`killed`, `survivors`, `misattributed`).
6. Commit cleanly on `study/j3o-g9-octonionic-mubs` (existing git author `shahid arifuddin <shahid@askaconsult.com>`, NO `Co-Authored-By:` trailer):
   `studies(j3o-g9-octonionic-mubs): clarify 2x Jordan-product normalization of G8 and standard 8/81 supremum`
7. Push to `origin study/j3o-g9-octonionic-mubs`.
8. Draft an `apros 0/0` PR comment for `Foundation-0/math0#521` (save to `/tmp/math0_521_comment.md`): explain the exact 2x vector / 4x squared-norm relation between McCrimmon `{x,y} = xy + yx = 2(X o Y)` (`sup|G_8|^2 = 32/81`) and standard `X o Y` (`G_8_std = grad_C Q_8`, `sup|grad_C Q_8|^2 = 8/81`), note that `G_9` is already in McCrimmon's textbook normalization (factor 1), cite the exact verified check/mutation/SHA counts, and end with `Posted via an automated research workflow on behalf of ahrazzle.`.
9. Verify `verify_apros_gate.py --dupes --strict /tmp/math0_521_comment.md` (`0/0`), post with `gh pr comment 521 --repo Foundation-0/math0 --body-file /tmp/math0_521_comment.md`, re-fetch the live comment via `gh pr view 521 --repo Foundation-0/math0 --json comments --jq '.comments[-1].body' > /tmp/math0_521_comment_live.md`, and verify `verify_apros_gate.py --dupes --strict /tmp/math0_521_comment_live.md` (`0/0`).
10. Clone fresh to `$HOME/.cache/pr_stage/math0_521_verify`, checkout `study/j3o-g9-octonionic-mubs`, verify `git rev-parse HEAD` matches pushed commit and `sha256sum -c SHA256SUMS.txt` exits `0` (`10/10 OK`).
11. Delete BOTH staging dirs and temp files: `rm -rf "$HOME/.cache/pr_stage/math0_521_norm_fix" "$HOME/.cache/pr_stage/math0_521_verify" /tmp/math0_521_comment*.md`, and confirm `STAGING_521_DELETED_OK`.

## Part 2 — Consolidated Canon Receipts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`
1. Read these compact headers (<= 25 lines each) to anchor exact SHAs/URLs:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/UPSTREAM_ISSUE_RECEIPT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/audit_astra79/ASTRA79_SPINORFLOW_AUDIT_REPORT.md` (first 25 lines)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi439_peachey2k2_kakko/PORTAL_KAKKO_DIGEST.md` (first 30 lines)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase1_closure/SHIP_N0SYS_PHASE1_RECEIPT.md` (first 25 lines)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus68_j3o_g9_supremum/OPUS68_J3O_G9_SUPREMUM_REPORT.md` (first 25 lines)
2. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`:
   - Under `LPI-438`, record `ASTRA-79` clean-room audit `COMPLETE & VERIFIED` (`2d783df901ab`, `6/6 SHA`, `R4 OK`, `59/59` muts, `TMP_BUILD_DELETED_OK`), live upstream issue `https://github.com/evaccorp/spinorflow/issues/1` (`0d8ba4f55434`, `apros 0/0` staged & live), and `ASTRA-81` 3-braid clean-room convergence lab (`59503f0262ad`, LIVE).
   - Under `LPI-436`, record `Foundation-0/n0sys#3` (`https://github.com/Foundation-0/n0sys/pull/3`, commit `9309ba9472a2`, `STAGING_DELETED_OK`, `apros 0/0`) SHIPPED LIVE.
   - Add `LPI-439` (`CLOSED_SATIRE_NOOP`, `2026-12-31T05:19Z`): `peachey2k2/kakko` @ `ae208e78`, MIT license, satire "C compiler" emitting prebuilt static `curl`, 1 minor Linux `/proc/self/maps`+`/proc/self/exe` page-aligned copy-elision trick (PR #4), 0 Law-5 exact-operator overlap across all 7 pillars (`PORTAL_KAKKO_DIGEST.md` `0c6b9e3a2b16`).
3. Append 1 line for `LPI-439` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (valid JSONL!) and 1 compact portal entry for `peachey2k2/kakko` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`.
4. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` with `evaccorp/spinorflow#1` (`POSTED_LIVE`), `Foundation-0/n0sys#3` (`OPEN_LIVE`), `Foundation-0/math0#526` (`OPEN_LIVE`, `4c0f8c2f69e7`, `studies/slow-factorial-graph-powers/`, CI 3/3 GREEN), and `Foundation-0/math0#521` normalization commit SHA.
5. Append concise entries to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` for:
   - `REAUDIT-OPUS66C` (`qwen4-max`, `PASS_WITH_FIXES`, `P0:0 | P1:0 | P2:3`, `838c158bfb1a`, `SNAP66C_DELETED_OK`) + shipped PR `https://github.com/Foundation-0/math0/pull/526` (`4c0f8c2f69e7`, `942ed186b33e`, `74/74` muts, CI 3/3 GREEN, `#54` `#issuecomment-8245145241`, `STAGING_DELETED_OK`),
   - `CLAUDE-OPUS-68B` (`claude-opus-5-6`, `sup||G_9||^2 = (50053+95489*sqrt(2329))/6718464` PROVED on spin-1 triples of `J_3(O)`, `c114b5d4a7ce`, `72/72` checks / `2,623` items, `86/86` muts, `R4 PASS`, `6/6 SHA`, cross-family RO audit `AUDIT-J3O-G9-SUPREMUM` LIVE on `qwen4-max`),
   - `ASTRA-79-SPINORFLOW-COMPILER-AUDIT` (`gpt-6.3-astra`, `2d783df901ab`, `6/6 SHA`, `R4 OK`, `59/59` muts, `TMP_BUILD_DELETED_OK`) + `evaccorp/spinorflow#1` live receipt (`0d8ba4f55434`, `apros 0/0`),
   - `Foundation-0/n0sys#3` (`9309ba9472a2`, `0b7f91fdde3f`, `STAGING_DELETED_OK`),
   - `Foundation-0/math0#521` normalization fix commit SHA + live comment URL,
   - `LPI-439` (`peachey2k2/kakko`, `0c6b9e3a2b16`, `CLOSED_SATIRE_NOOP`),
   - Preregistration SHAs for `ASTRA-80` (`b05683dfd4a8`) and `ASTRA-81` (`59503f0262ad`).
6. Verify `EXPERIMENTATION_QUEUE.md` open WIP stays `<= 25` and run `$HOME/.local/bin/aletheia diagnose` (confirm `HEALTHY`).
7. Write compact receipt (`<= 35` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus64_j3o_g9_octonionic_mubs/MATH0_521_NORM_FIX_RECEIPT.md` with commit SHA, live comment URL, fresh-clone `10/10` SHA check, `apros 0/0`, `STAGING_521_DELETED_OK`, and updated canon file SHA-256s.

ALETHEIA-SCOPE: systems

The PI just notified us that a **brand-new convergence note was added to `Foundation-0/math0` PR `#147`** (~2026-12-16 14:30Z), strengthening its portal value — AFTER `task-59002` (`LPI-118`) had already started!

Your job is to inspect the brand-new convergence note / commits / comments on `Foundation-0/math0#147`, merge its insights with whatever `task-59002` already produced in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_math0_pr147_rational_abc/`, and excavate every concrete mathematical convergence (`SOP-1`, `SOP-5`, `SOP-19`, `SOP-27`)!

STRICT GUARDRAILS:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` before drafting any public `Foundation-0/math0` PR or reply. Author+committer: `Ahraz Arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By` trailers, ZERO internal IDs (`LPI-*`, `SOP-*`, `EXP-*`, `Track S*`, `KG-*`, `CS-*`, `K-15`, `AUDIT-*`) in public files, ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/model/vendor names, ZERO bare `assert`s.
2. ZERO Law-5 vocabulary smuggling: strip all labels (`Stage A -> Stage B`) to exact typed operators and test every claimed convergence with independent **exact-$\mathbb{Z}/\mathbb{Q}$ (`fractions.Fraction`, `int`)** checks! Honestly tag `N0` vs `N1`!
3. DO NOT run `lake build` (`LAKE_BUILDS=0`), DO NOT push to PR `#147`'s branch or merge `#147`, and DO NOT open third-party PRs (`THIRD_PARTY_PRS=0`).
4. Clean up any temporary clone under `$HOME/.cache/aletheia-work/portal_pr147_note` (`CLEANUP_OK`). `PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`.

STEP 1 — FETCH THE LATEST PR `#147` STATE (NEW CONVERGENCE NOTE + COMMITS + COMMENTS)
- Run `gh pr view 147 -R Foundation-0/math0 --json title,body,commits,files,comments,reviews,headRefOid,updatedAt` and fetch the FULL latest diff/files (especially any newly added convergence note file or new PR comment added after `14:10Z`!).
- Also read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_math0_pr147_receipt.txt` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_math0_pr147_rational_abc/` (if `task-59002` has finished) so you build seamlessly on top of `task-59002` with ZERO duplication!

STEP 2 — TURN-0 DOMAIN-STRIPPED INTERPOSITION (`SOP-19`) + EXACT-Z/Q PROBES
- Strip the brand-new convergence note's mathematical structures to bare operators (`Stage A -> Stage B`) and run:
  `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "math0#147 New Convergence Note" --text "<bare operators from the new convergence note>" --json`
  saving hits to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_math0_pr147_rational_abc/interpose_new_note_hits.json`.
- Independently test EVERY exact mathematical bridge, formula, parameter ratio, auxiliary-polynomial / valuation / barrier / invariant claim surfaced by the new convergence note using exact-$\mathbb{Z}/\mathbb{Q}$ arithmetic!
- Write a standalone **stdlib-only** exact verifier `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_math0_pr147_rational_abc/verify_pr147_new_convergence_note.py` (`0` bare `assert`s, `3x -I PASS`, `>= 3` negative mutation rejections, deterministic JSON `PR147_NEW_CONVERGENCE_CERT.json`).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_math0_pr147_rational_abc/REPORT_PR147_NEW_CONVERGENCE_NOTE.md` (and if you prove a genuine `N1` theorem or exact cross-pillar operator identity, execute full `L0->L5` `SOP-27` Why-Peel + `U-1..U-5` Neighbor Excavation in `SOP27_WHY_PEEL_PR147_CONVERGENCE.md` + `FUTURE_BACK_UNLOCKS.md`, ship a clean companion PR to `Foundation-0/math0` crediting `abu-aska` & `#147`, and clear `breakthrough_autopeel_check.py --mark-peeled`!).
- If the new note is also a direct question or invitation for response on `#147`, note whether a brief appreciative `apros` reply on `#147` is helpful — only post a comment on `#147` if it adds genuine verified mathematical value (zero noise!).

STEP 3 — AUDIT, LEDGERS & RECEIPT
- Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Run `$HOME/.local/bin/aletheia audit-check` & `--safety-scan --safety-max-file-bytes 33554432` on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_math0_pr147_rational_abc/` (`0` findings).
- Write `<= 25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_math0_pr147_new_note_receipt.txt` summarizing:
  - Exact content of the new convergence note on `math0#147` (commit/comment timestamp & author)
  - Verified exact-operator bridges (`N0`/`N1`, zero smuggling) & `SOP-19` hits
  - `VERIFY_3X_I`, `CERT_SHA256`, `AUDIT_CHECK`, `SAFETY_SCAN`
  - `COMPANION_PR` (URL or `NONE`), `COMMENT_URL` (URL or `NONE`)
  - Concrete next high-EV mathematical attack unlocked by the note
  - `THIRD_PARTY_PRS=0 LAKE_BUILDS=0 BARE_ASSERTS=0 PATH_LEAKS=0 CLEANUP_OK`

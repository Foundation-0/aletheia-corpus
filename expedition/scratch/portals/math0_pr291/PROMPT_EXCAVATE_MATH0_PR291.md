# Task: Full Portal Excavation, Steelman, Exact Verification & SOP-27 Peel of Peer Input in `Foundation-0/math0` PR `#291` (`LPI-200`)

The PI flagged significant peer input in `Foundation-0/math0` PR `#291`. Perform a thorough, full-text portal excavation (ZERO skimming, `K-11`!), exact-operator extraction (`Law 5` Stage A→B), `SOP-19` interposition, `SOP-27` recursive Why-Peeling (with `T1–T4` false-bedrock sieve), and immediate verification of all claims/code/proofs in PR `#291`.

## Steps
1. **Full-Text Fetch (`SOP-9`, `SOP-18`):**
   - Fetch complete PR metadata, body, ALL issue comments, ALL review comments, ALL commits, and the full paginated file list of `Foundation-0/math0#291` via `gh` CLI (`gh pr view 291 --repo Foundation-0/math0 --json ...`, `gh api --paginate repos/Foundation-0/math0/pulls/291/files`, `gh api --paginate repos/Foundation-0/math0/issues/291/comments`, `gh api --paginate repos/Foundation-0/math0/pulls/291/comments`).
   - Check out PR `#291` into an isolated scratch clone at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/pr291_repo` (DO NOT dirty `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0`!) and read EVERY changed/added file in full (prose, markdown, math, Python, Lean, JSON, etc.).
   - Check author's other public repos/open PRs on `Foundation-0/math0` if newly updated (`SOP-10`).
2. **Exact Verification (`Law 3`):**
   - If PR `#291` contains Lean 4 files: run `lake build` + `$HOME/.local/bin/leanchecker --fresh` + `#print axioms` + check for `sorry`/`axiom`/`native_decide`/`set_option` relaxations.
   - If PR `#291` contains Python/scripts or concrete mathematical claims/inequalities/formulas: build an independent zero-shared-code exact-$\mathbb{Q}$ (`int`/`Fraction`) verifier in `scratch/portals/math0_pr291/verify_pr291.py` (0 floats, 0 bare asserts) and run `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`).
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`) & Historical Interposition (`SOP-16`):**
   - Strip labels (`Stage A→B`) to raw mathematical operators and run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "Foundation-0/math0 PR #291" --text "<stripped operator summary>" --json` (save JSON output to `scratch/portals/math0_pr291/interpose_pr291.json`).
   - Check exact-operator intersections with our active frontier tracks (`DAZE`/`LPI-195`/`LPI-197`, `abc`/curvature-rigidity, `continuum`, `FastJL`, `Steinke–Zakynthinou CMI`, `VP≠VNP`, `BSD`, `verge`, `Bayt al-Ḥikma`).
4. **Recursive Why-Peeling & Puzzle-Artwork Framing (`SOP-27` + `LPI-150`):**
   - Apply `T1–T4` false-bedrock sieve to the peer's core mechanism and any obstructions/gaps.
   - Steelman (`Law 2`/`2b`): separate prototype friction from true mathematical structure; identify what unlocks next (`SOP-22` `U-1..U-5`: highest-leverage theorem, formalization, strengthening, or collaboration follow-up we should immediately execute or respond with!).
5. **Ledger Capture (`SOP-7`/`SOP-12`, enforcing WIP `<=25`):**
   - Append `LPI-200` to `cartography/PI_INBOX.jsonl`, `cartography/PI_IDEAS_LEDGER.md`, `cartography/frontier_portals.md`, `cartography/EXPERIMENTATION_QUEUE.md` (close a shipped row 1-for-1 if needed to keep `<=25`!), and `verification/AUDIT_LOG.md`.
   - Do NOT merge, comment on, or push to PR `#291` yet — present the full verified synthesis and concrete action options first!

## Output
1. Full deep analysis: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/MATH0_PR291_ANALYSIS.md`
2. Concise `<=30`-line executive receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_MATH0_PR291_EXCAVATION.md` containing:
   - Author, title, branch, head SHA, file/comment counts, exact core claim(s) & formulas verbatim,
   - Verification results (Lean build / `leanchecker` / `#print axioms` / exact-$\mathbb{Q}$ `3× R4` SHA-256),
   - Exact `SOP-19` / cross-track operator convergences (zero smuggling),
   - `SOP-27` bedrock peel (`T1–T4` verdict: genuine bedrock vs gap/obstruction),
   - Top 2–3 immediate high-value follow-up strikes / collaboration actions we should execute next!

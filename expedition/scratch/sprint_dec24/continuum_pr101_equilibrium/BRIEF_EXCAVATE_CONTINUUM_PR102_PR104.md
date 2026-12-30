# Task: Lossless T⁰ Excavation & Exact-Operator Comparison of `Foundation-0/continuum#102` (Updated) and `#104` (New Draft PR) vs Our `#103`

You are a CPU/network-only portal excavation worker (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`). Do NOT run GPU workloads, do NOT run `lake build` or Lean, and do NOT post any GitHub comments or push any commits.

## Disk & Sandbox Hygiene
- Disk headroom is tight (`/home` ~27 GiB free). If you clone any branch to read full files, use `git clone --depth 1 --single-branch` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/tmp_repos/` (NEVER `/tmp`), copy/extract key raw T⁰ files or summaries into `peer_pr_excavation/`, and DELETE `tmp_repos/` before exiting!
- Never inspect or leak secrets, `.env`, or host paths in public outputs.

## What to Excavate (Full T⁰ — Zero Skimming!)
1. **`Foundation-0/continuum#102` (Updated Draft PR by `orda-aska`):**
   - Fetch full metadata, commit list, PR body, ALL PR comments & review comments (`gh pr view 102 --repo Foundation-0/continuum --json ...` and `gh api`).
   - Fetch/read the FULL raw text of every new or updated file in `#102` (do not skim truncated diffs!).
   - Record exact commit SHAs, file list, line counts, CI check status, and every mathematical claim, equation, code/Lean artifact, or obstruction stated.
2. **`Foundation-0/continuum#104` (New Draft PR by `orda-aska`):**
   - Fetch full metadata, commit list, PR body, ALL PR comments & review comments.
   - Fetch/read the FULL raw text of EVERY file added/modified in `#104`.
   - Record exact commit SHAs, file list, line counts, CI check status, and every mathematical claim, equation, proof, script, or obstruction stated.
3. **Check Our Draft PRs & Related Peer Activity:**
   - Check CI status and any comments on `Foundation-0/continuum#101`, `#103`, `Foundation-0/gravity#41`, `Foundation-0/physics0#25`.
   - Check if `orda-aska` opened any other new PRs or branches across `Foundation-0/{continuum,gravity,physics0,definition,math0}` in the last 24h!
4. **Exact-Operator Comparison & Law-4 / Law-5 Audit vs Our Work (`#103`, `gravity#41`, `physics0#25`):**
   - Compare every theorem, formula, sign convention, physical claim, and obstruction in updated `#102` and `#104` against our Track A report (`track_a_opus56/OPUS56_LPI421_TRACK_A_REPORT.md`), Track B report (`track_b_astra/ASTRA_LPI421_TRACK_B_REPORT.md`), `EntropicMadelung` Lean 4.36.0 (`lean4_pr101/OPUS56_LEAN4_PR101_REPORT.md`), and prior-art receipt (`PRIOR_ART_BIANC_STABILITY.md`: Stelle 1977/78, Pereira `arXiv:2607.18518`, Gohar `arXiv:2610.19106`).
   - Specifically separate:
     - **A. Independent Convergences:** exact formulas/theorems where `#102`/`#104` and `#103` independently reach the same answer (or different parametrizations of the same exact object).
     - **B. New High-Value Territory in `#102`/`#104` NOT yet in `#103`:** new exact operators, physics/math conjectures, proofs, or Lean/numerical claims we should immediately verify/why-peel with pure math (`Opus 5.6`) and ML (`Astra`)!
     - **C. Discrepancies, Potential Bugs, Sign/Factor Issues, or Law-4 Prior-Art Gaps** in `#102`/`#104` (or in `#103`!) — list exact file:line citations and exact equations so nothing is vague.
     - **D. Path-Collision & Collaboration Check:** confirm whether `#102`, `#104`, and `#103` collide on any file paths, and propose exact concrete collaborative updates for `#103` (including what new results from our side — e.g., our Commit #3 Lean 4.36.0 315-theorem package, M1/M3 Stage-2 ML bridge, or responses to `#102`/`#104` — should go into `#103` next!).
5. **SOP-19 Domain-Stripped Interposition:**
   - Strip `#104` (and updated `#102` deltas) to bare mathematical operators and run:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "Foundation-0/continuum PR #102 update + PR #104" --text "<stripped operator primitives>" --json`
   - Record top hits and any genuine Law-5 exact-operator cross-pillar seams (no vocabulary smuggling).

## Required Output Report
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/PR102_PR104_EXCAVATION_REPORT.md` starting with:
`# VERDICT: PR102_PR104_EXCAVATED`
Include:
1. Executive table of `#101`, `#102`, `#103`, `#104` (+ any sibling PRs across `gravity`/`physics0`/`definition`/`math0`): HEAD SHA, draft status, file counts, CI checks, comments.
2. Lossless T⁰ summary of updated `#102` (exact delta + exact equations/claims/files).
3. Lossless T⁰ summary of new `#104` (exact equations/claims/files/Lean or code status).
4. Four-part comparison matrix (Convergences / New Territory to Peel / Discrepancies or Prior-Art Flags / Zero-Collision Next Update Plan for `#103`).
5. SOP-19 interposition hits (bare-operator only).
6. Confirmation `tmp_repos/` cleaned up and `df -h /home`.

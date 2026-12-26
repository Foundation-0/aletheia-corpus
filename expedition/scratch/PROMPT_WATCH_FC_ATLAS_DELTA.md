# LPI-140 Live Delta Sweep: `google-deepmind/formal-conjectures` & `facebookresearch/atlas-lean` (Commits + Open/Merged PRs)

Be blazing fast (<=8 tool turns, batch shell/gh/python calls!).

Target repos:
1. `google-deepmind/formal-conjectures`
2. `facebookresearch/atlas-lean`

Steps:
1. Ensure `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/` exists. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/fc_atlas_watermark.json` if it already exists (for baseline timestamps/SHAs); otherwise default baseline to `2026-12-18T14:00:00Z` (just after our earlier full sweeps!).
2. Query BOTH repos cleanly via `gh api` (in one batched Python helper script in `scratch/portal_watch/run_delta_sweep.py`, run with `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`):
   - **Commits on default branch (`main`):** latest 40 commits since baseline (or last 12 hours), extracting SHA, author, timestamp, commit message, and touched files/problem IDs.
   - **Recently merged PRs:** latest 40 closed/merged PRs sorted by `updated` desc since baseline (`merged_at != null`), extracting PR#, title, author, merged_at, labels/files.
   - **Newest open PRs (created/updated since baseline):** latest 100 updated open PRs on `formal-conjectures` AND latest 200 updated open PRs on `atlas-lean` (noting total open PR count & velocity delta vs our earlier `23,447` baseline!).
3. **High-Signal Filter & Collision/Cross-Pollination Scanner:**
   Scan ALL new commits, merged PRs, and newly created/updated open PRs against:
   - **Our active Erdős targets:** `#151, #195, #243, #273, #311, #361, #600, #616, #628, #642, #644, #686, #1056, #1082` (ALERT immediately if ANY new commit/PR touches these!).
   - **Our active math/physics/lattice pillars:** Bell numbers / `54767` / Touchard, Fuss–Catalan, supercongruences, 600-cell / $H_4$ / spherical designs / kissing numbers, Leech / $E_8$ / lattices / Banaszczyk / discrete Gaussian, Schur complements / effective resistance / graphs, Strassen / matrix multiplication / tensor rank, Kerr / relativity / Penrose / Hawking mass, Krawtchouk / Delsarte / trifference / Černý, discrete harmonic / ISP / Fejér–Riesz, Farey / Stern–Brocot / Dedekind / continued fractions, Ramsey / hypergraph transversals / Kneser.
   - **High-signal newly solved / closed conjectures** (especially newly merged full proofs on `formal-conjectures` and newly merged/high-activity PRs on `atlas-lean`!).
4. Save:
   - Updated watermark `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/fc_atlas_watermark.json` (recording latest `main` SHA, latest merged PR#, latest open PR#, total open PR count, and UTC timestamp for both repos).
   - Detailed delta dump `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/LATEST_DELTA_REPORT.md`.
   - Compact <=30L executive digest `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/LATEST_DELTA_SUMMARY.md` with: exact counts (new commits, newly merged PRs, newly opened PRs, open PR velocity), **Collision Alerts** (0 or exact PR#s), **Top 10 High-Signal New Commits / Merged PRs / Open PRs** across both repos, and exact next-sweep watermark.

# Task: Excavate New Commits on `Foundation-0/math0#270` (Post-`2d8d9702`) + Check `#211` Head + Draft Both Collaborative PR Comments

You are excavating the latest commits on **`Foundation-0/math0` PR #270** (and checking whether **PR #211** also received any new commits) so we can verify every new claim with exact arithmetic and post accurate, high-signal collaborative technical comments on both PRs.

## Prior Baseline Already on Disk
- Prior `#211` & `#270` report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr211_270/REPORT.md` & `SUMMARY.md`
- Prior `#270` `PEELING.md` (`2d8d9702`) report & 791-check oracle:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr211_270/pr270_peeling/REPORT_PEELING.md`
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr211_270/pr270_peeling/SUMMARY_PEELING.md`
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr211_270/pr270_peeling/verify_peeling_deeper.py`

## Output Directory
Write all artifacts inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr211_270/pr270_latest/`

## Exact Steps
1. **Fetch Live State of PR #270 and PR #211:**
   - Run `gh pr view 270 --repo Foundation-0/math0 --json commits,comments,files,headRefOid,headRefName,title` and `gh pr view 211 --repo Foundation-0/math0 --json commits,comments,headRefOid,title`.
   - Clone or fetch the latest `pull/270/head` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr211_270/pr270_latest/checkout` (shallow fetch `git fetch --depth 20 origin pull/270/head:pr270`).
   - Identify ALL commits strictly after `2d8d9702`, list every added/modified file, and read all new markdown/code/Lean/Python files in full (do NOT skim!).
2. **Independent Verification & Law-5 / SOP-27 Peel on New Commits:**
   - Replay any new scripts/Lean/SHA256SUMS shipped in the new commits (under 3-mode R4: `-I -B`, `-I -O -B`, `-I -B -W error`).
   - Write an independent exact-arithmetic (`int`, `fractions.Fraction`, 0 floats, 0 bare `assert`s) verifier `verify_pr270_latest.py` testing the new claims, checking whether the new commits already resolved/overlapped any of our `Q1`–`Q5` findings (especially Hessenberg cyclic peak $D_{m^R}(C_{(m^{R+1}+1)^R}) = R+2$, Abelian group-exponent split, 4,088 Graver basis, $p$-adic Vandermonde residual, or Sturm cubic stability), and pushing one layer deeper on any brand-new conjectures/open questions introduced in the new commits!
   - Run `3× R4` byte-identical parity on `verify_pr270_latest.py`.
   - Run SOP-19 interposition:
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "Foundation-0/math0 PR 270 latest commits" --text "<concise domain-stripped primitives>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr211_270/pr270_latest/interpose_latest.json`
   - Clean up the temporary git checkout directory (`rm -rf .../checkout`) once done so disk stays lean, keeping only our analysis/scripts/drafts.
3. **Write 4 Clean Artifacts:**
   - `REPORT_PR270_LATEST.md` — full technical report of the new `#270` commits, exact verifications, agreements/corrections/new discoveries, and recommended follow-up strikes.
   - `SUMMARY_PR270_LATEST.md` (<=30 lines) — crisp executive brief for the coordinator & PI.
   - `COMMENT_PR211.md` — ready-to-post collaborative technical comment for `Foundation-0/math0#211` (`@abu-aska`): clear, direct, collegial mathematical peer review (zero `[REDACTED_SECRET:unix_home_path]`, zero internal IDs like `LPI-`/`SOP-`/`CS-`/`EXP-`/`pp1..5`, zero model/CLI/vendor names). Highlight exact confirmations, key corrections/sharpenings (e.g., Witt $\mathbb{F}_p$-rank, Lagarias Pell NP cert bridge, Waring $E(2)=86$ / sub-7.375 `abc` in `#268`), and concrete next collaborative steps.
   - `COMMENT_PR270.md` — ready-to-post collaborative technical comment for `Foundation-0/math0#270` (`@zero-aska`), **fully updated for the brand-new commits past `2d8d9702`**: direct, rigorous, collegial technical review (zero `[REDACTED_SECRET:unix_home_path]`, zero internal IDs, zero model/CLI/vendor names). Include exact replay results, our exact answers to `Q1`–`Q5` (Hessenberg tilted lattice + Abelian group-exponent split refuting Hajós-slack, 4,088 Graver basis, Vandermonde residual & $p \nmid c$ dichotomy, split-graph boundary, radical-free Sturm), AND our fresh exact verifications/insights on the brand-new commits!
4. **Do NOT post the comments to GitHub yourself** — the coordinator will inspect and post them via `gh pr comment`.

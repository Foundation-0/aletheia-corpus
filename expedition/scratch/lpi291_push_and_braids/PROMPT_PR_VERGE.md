# Wire Copositivity Adapter & Exact Fibre-Pricing Oracle into `Foundation-0/verge` and Open PR

Create a clean PR on `Foundation-0/verge` wiring our two verified problem adapters into the live Verge codebase:
1. **Copositivity / Rank-3 Spectral Turan Adapter** (from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi290_why_peel_push/c2_spectral_turan_verge/bridge4_verge_copositivity.py`), replacing its 4 local stand-in stubs with the **live Verge modules** so Gate 0, archive retention, and M9 run end-to-end!
2. **Union-Closed Fibre-Pricing Column-Generation Oracle Plugin & Retention Ablation** (from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi290_why_peel_push/c4_union_closed_verge/bridge5_fibre_pricing.py`), cleanly separating the exact pricing oracle (`269,385x` fibre reduction on `23/47`) from archive retention (`7 -> 4` master pool compaction) with an honest benchmark and ablation harness!

## Strict Safety & Repo Hygiene Rules
- NEVER modify `[REDACTED_SECRET:unix_home_path]/Projects/verge` directly!
- First check `gh pr view 34 --repo Foundation-0/verge --json state,headRefName` and inspect `[REDACTED_SECRET:unix_home_path]/Projects/verge` branches (`origin/main` vs `origin/feat/regime-gated-meta-search`) to see which branch already holds the 4 sibling Verge modules that `bridge4_verge_copositivity.py` imports!
  - If PR #34 is merged into `origin/main` (or if `origin/main` has those modules), branch `feat/copositivity-adapter-and-pricing-oracle` off `origin/main` in a temporary worktree `/tmp/verge-pr-adapters`.
  - If those 4 sibling modules live only on `origin/feat/regime-gated-meta-search` (PR #34 still open), branch `feat/copositivity-adapter-and-pricing-oracle` off `origin/feat/regime-gated-meta-search` and set `--base feat/regime-gated-meta-search` (or note the dependency clearly on the PR)!
- Replace the 4 local stubs in `bridge4_verge_copositivity.py` with real imports from Verge's modules so Gate 0 and live M9 actually execute!
- Verify BOTH adapters + unit/integration tests + tamper rejections (`6/6` copositivity tampers, rank-2 control exact `1/2`, `omega=3` admitted, pricing oracle controls `27/55` and `23/47` + retention ablation) under 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) and run Verge's existing test suite so zero regressions are introduced!
- Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py` on all added/edited `.md` and `.py` files -> `ok=True` (`dash=0`, `home=[]`, `id=[]`, `priv=[]`). Zero `__pycache__`.
- Commit cleanly, push branch, open a clean `apros`-audited PR on `Foundation-0/verge`, and remove the temporary worktree (`/tmp/verge-pr-adapters`).
- Write a `<=20` line receipt to `RECEIPT_PR_VERGE.md` in the current working directory with PR URL, base branch, commit SHA, live Gate 0 / M9 / test results, R4 stdout SHA-256, and hygiene check.

# Finisher for `Foundation-0/verge` PR (`feat/copositivity-adapter-and-pricing-oracle`)

Your prior run ALREADY wrote all files in `/tmp/verge-pr-adapters` (branch based off PR #34 commit `21971f5`, `feat/regime-gated-meta-search`):
- `verge/copositivity.py`
- `verge/fibre_pricing.py`
- `tests/test_copositivity_adapter.py`
- `tests/test_fibre_pricing.py`
- `tests/bench_fibre_pricing.py`
- `docs/copositivity-and-fibre-pricing.md`
- `docs/meta-search.md`

Finish cleanly within 200 seconds (do NOT rewrite files that already work!):
1. Remove any stray `lean/.lake` untracked dir if not `.gitignore`d (do NOT commit build artifacts or `__pycache__`!).
2. Run ALL new tests + Verge's existing test suite (`pytest` / `unittest` / R4 3-mode `-I -B`, `-I -O -B`, `-I -B -W error` on the new verifiers/tests) and verify:
   - Live Verge Gate 0, archive retention, and M9 run end-to-end with zero stubs (`verge/copositivity.py`), `6/6` tampers rejected, rank-2 control exact `1/2`, `omega=3` admitted.
   - `verge/fibre_pricing.py` reproduces the `27/55` and `23/47` pricing controls + honest retention ablation.
   - Zero regressions on existing Verge tests.
3. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py` on all added/modified `.py` and `.md` files -> `ok=True` (`dash=0`, `home=[]`, `id=[]`, `priv=[]`). Verify zero `__pycache__`.
4. Commit cleanly to `feat/copositivity-adapter-and-pricing-oracle`, push to `origin`, open a clean `apros`-audited PR on `Foundation-0/verge` with `--base feat/regime-gated-meta-search` (noting cleanly in the PR body that it stacks on PR #34's regime-gated meta-search modules!), and remove `/tmp/verge-pr-adapters` cleanly (`git -C [REDACTED_SECRET:unix_home_path]/Projects/verge worktree remove --force /tmp/verge-pr-adapters` after confirming clean push!).
5. Write `<=20` line receipt `RECEIPT_PR_VERGE.md` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/` with PR URL, base branch, commit SHA, test/Gate 0/M9 results, R4 stdout SHA-256, and hygiene check.

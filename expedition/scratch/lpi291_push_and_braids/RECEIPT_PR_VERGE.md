# Receipt: Foundation-0/verge copositivity adapter + fibre pricing
- PR: https://github.com/Foundation-0/verge/pull/35
- Branch: feat/copositivity-adapter-and-pricing-oracle; base: feat/regime-gated-meta-search (PR #34, still open)
- Pushed commit: 9520d5524a7144ddb510e0ec290a551eb0577ffd
- Files (7): docs/meta-search.md (M); docs/copositivity-and-fibre-pricing.md, verge/copositivity.py,
  verge/fibre_pricing.py, tests/test_copositivity_adapter.py, tests/test_fibre_pricing.py,
  tests/bench_fibre_pricing.py (A). lean/.lake was not staged.
- R4 parity (-B / -O -B / -B -W error), stdout identical across all 3 modes, rc=0:
  - test_copositivity_adapter sha256 f4aca10520deff05... (prefix)
  - test_fibre_pricing sha256 4b55efa69f5d3938... (prefix)
  - test_verge_independent sha256 3b895c9dc1c01782... (prefix)
  - bench_fibre_pricing: rc=0 in all modes, ~2.3s; stdout differs ONLY in printed wall-clock timings
    (identical after stripping them); hashes a=1eff949bf2758bcd b=1043c6aa763fe5d3 c=b68426da92b6b84e
- Existing suite tests/test_verge_independent.py: passes in all 3 modes.
- Bare assert in the 5 new .py files: 0.
- Hygiene: audit_hygiene.py ok=True on all 7 files (0 dashes, 0 host paths, 0 internal IDs, 0 private names);
  no __pycache__. The script was at scratch/math0_blog_writeups/, not the path in the prompt.
- Retention note: the repo has no top-k vs diversity retention ablation (only tight vs all), so the
  PR does not claim one and says no other policies were ablated.
- Cleanup: /tmp/r4out removed; worktree /tmp/verge-pr-adapters removed and confirmed gone.
- Caveat: tests were run via PYTHONPATH, not -I; the live M9 step needs lake/leanchecker.

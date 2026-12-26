# Receipt: push of historical-operator C trace + six unopened doors to bayt-al-hikma

- PR: https://github.com/Foundation-0/bayt-al-hikma/pull/41 (branch feat/historical-operator-c-trace, base main)
- Commit: 0354247f5a938b4e935cf7727795bfc3900e3aa7 (7 files under studies/historical-operator-c-trace/, no binaries)
- Tracker comment: https://github.com/Foundation-0/bayt-al-hikma/issues/14#issuecomment-7957397537
- hist_op_matcher --self-test: PASS (exit 0), overall PASS
- hist_alg_sieve --self-test: PASS (exit 0), 29/29 PASS
- Both compiled with gcc -std=c11 -O3 -Wall -Wextra -Werror -pedantic, zero warnings; runs on packaged JSONs exit 0, empty stderr
- Sieve output on public ALGEBRAIC_OBJECTS_PURE_MATH.json byte-identical to pre-publication baseline; matcher deterministic statistics identical (tags, lineage, hubs, all pair stats, orphans), 0 Holm-significant at B=100,000 and B=1,000,000 on the public copy
- 3-mode R4 (python3 -I -B / -I -O -B / -I -B -W error): rc=0, empty stderr, bit-identical stdout SHA-256 1536c8530fbd4efd5152b536f96ae6dd8a6d59b81309fec1bb5906fb02924a2f (10,390 checks, 19 tamper reasons), zero __pycache__
- audit_hygiene.py: ok=True, zero findings on all 7 files (file mode and dir mode, rc=0)
- Cleaning applied to public copies: schema lpi293.* -> hist_trace.*, id sgq4_p537 -> spectral_grad_quartic_p537, class_label SGQ4 removed, 7 em dashes replaced in catalog bare_formula strings
- Worktree [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_bayt_lpi293 removed cleanly (git worktree list shows only the main checkout); build_tmp/ deleted before commit
- Verification artifacts kept at [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hist_trace_baseline/

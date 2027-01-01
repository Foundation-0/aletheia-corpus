# SHIP RECEIPT: math0 curve389 deep targets PR

PR: https://github.com/Foundation-0/math0/pull/593
Commit: bb6517807351c2dd562a3aaa4dcafaab1a190f20
Branch: studies/curve389-deep-targets-parts-i-v-xii-xviii-xx

## Stdout SHA-256 (3-mode byte-identical, RC=0, 0B stderr, PYCACHE=0)
- verify_curve389_xx_xviii.py: 37440185a1f52e861e5304bb0ed72f933dde89c84a46e66d880c3de2067cbea8
- verify_curve389_i_v_xii.py: 465acffbfac5e7fb675f4227307e687de620703ec6ce0acae205663647e197b2
- verify_curve389_deep_independent.py: f79d44c0e34575bc7b0ad39a7f4eacbadeee630671fef8638f4f151d28b0f7d7

## Check counts
- Independent oracle: 285 total = 200 VERIFIED + 14 FALSIFIED + 64 NULL-CAUGHT + 7 BOUNDARY, 0 FAIL, 0 NULL-MISSED
- I_V_XII script: ALL CHECKS PASSED (exit 0)
- XX_XVIII script: ALL CHECKS COMPLETED (exit 0)

## Gates
- apros gate --dupes --strict: README.md 0/0, PR body (local + live) 0/0
- Pre-existing study .md files: 0 failures (paragraph-length warnings on verbatim quotes only)
- SHA256SUMS.txt: sha256sum -c PASS (7/7 files)
- Scrub: 0 em/en dashes, 0 /home/ paths, 0 campaign IDs, 0 model/vendor names (openai/math retained as upstream provenance)

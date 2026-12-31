# SHIP RECEIPT: SOL55 SKI conservation cube + Z/p^2Z differential rings

- PR: https://github.com/Foundation-0/math0/pull/581 (OPEN, base main, head feat/ski-conservation-cube-and-mod-p2-differential-rings, commit 4fb6be46).
- Bundle: studies/ski-conservation-cube-and-mod-p2-differential-rings/ with README.md, MANUSCRIPT.md, verify_ski_diff_rings.py, independent_oracle.py, mutate_ski_diff_rings.py, SHA256SUMS.txt (sha256sum -c: 5x OK; manifest digest 7d9a7fea...c25e7).
- Gates in CWD and in clone: verify + oracle exit 0 under -I -B, -I -O -B, -I -B -W error with 0-byte stderr and byte-identical stdout (verify ~6.5s, oracle 10-21s, both <=90s); mutation suite 13/13 killed under both modes, 0 crash-as-kill, 0 survivors (65.6s); PYCACHE=0, LEAKS=0.
- Audit closures shipped: P1-1 pure-S right-edge potential removed, counterexamples S(SS)SS (delta 0) and S(S(SS)S)SS (delta -2) noted, depth-sum potential (-|x|) proved, all 429 pure-S 8-leaf trees (626 trees sizes 1-8, 286 edges) verified directly acyclic; P2-1 exact Legendre valuation v_p(alpha!)=floor(alpha/p) stated and machine-checked; P2-2 no dangling RECEIPT.md, reproduction references only shipped files.
- apros gate --dupes --strict: README.md + MANUSCRIPT.md 0 failures / 0 warnings (British spelling, zero em/en dashes, no internal IDs/paths/model names); PR body 0/0 locally and re-fetched live from PR 581 (content identical, one Automated posting line).
- Cleanup: /dev/shm/ship_math0_sol55_ski_diff_rings and /dev/shm/pr_body_sol55.md removed; pre-existing sol46/sol48 files left untouched.

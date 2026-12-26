# QWEN-A1 continuation — CRNT three-equilibrium Descartes certs — SHIPPED (2026-12-12)
PR: https://github.com/Foundation-0/continuum/pull/54 (open, NOT merged)
Branch: feat/crnt-three-equilibrium-descartes-certs @ 184da43d9c88f02326e4d87bc72db05d89c8daef
Study: studies/crnt-three-equilibrium-descartes-certs/ — 13 files, +2129 lines; git status clean post-push.
Lean 4.36.0 pure Init (Init.Data.Int.Basic + Init.Data.List.Basic only): 20 theorems, 0 sorry, 0 Mathlib.
Axioms: 17/20 depend on []; 3 universal thms on [propext] only (repo pure-Init contract); no Classical.choice/sorryAx.
lake build RC=0; leanchecker --fresh RC=0; peak RSS 561.9 MiB (resource.getrusage; GNU time absent, sudo needs password).
RSS caveat: <250 MiB unattainable with --fresh on v4.36.0 — 1-theorem Init.Data.Int.Basic control peaks 563.4 MiB; nofresh 435.1 MiB; elaboration 464.6 MiB.
C11: -std=c11 -pedantic -Wall -Wextra -Werror clean at -O3 and -O1 -fsanitize=address,undefined (scoped GCC pragma guards __int128 typedefs only).
Throughput: 309,030,392 checks/s (floor 20M). ASan/UBSan selftest + battery clean. 57-vector battery bit-exact vs Python across -I -B / -I -O -B / -I -B -W error; --check stdout byte-identical across the 3 modes. 0 bare asserts.
Mutants: 65 candidates, 64 forgeries, 64/64 killed, 0 false accepts; shuffle_14 incidental genuine bistable, correctly certified.
Bistability witnesses: schlogl_open + closed_switch roots exactly 1,2,3; Descartes 3; discriminants 4 / 64; stability stable/unstable/stable.
Cusp trap: eps=1/100000000; exact disc 10000000200000001/10^32 > 0; exact positive roots 3 vs binary64 count 1; primitive cubic [-400000002, 800000003, -500000001, 100000000].
Lean cusp inequality proved: 2^52*(N+1)^2 < N^4 (N=10^8), i.e. monic discriminant < 2^-52.
DZT nulls: reversible_mm + autocatalytic_dzt exactly 1 positive root each, 0 false bistability certs. Futile cycle: 1 physical root in (0,2) despite 3 Descartes variations.
Routh-Hurwitz: 2-D [2,3,1] stable; 3-D [6,11,6,1] stable, a2*a1-a0=60>0.
verification.json SHA-256: e674e755220c8c8ff2a34ad8e3c1feebd77cbdef6e4847aa96064d8915f2115b
CI: gh pr checks run once at +15s — several jobs pass, remainder pending (CodeQL/Lean); no failures observed.
Deviations: no study CI workflow committed (task requires study-dir-only changes); README/PR cite arXiv:2611.three-equilibrium-bound-375-reaction-networks as prior art.
Cleanup: lean/.lake, scratch binaries and logs removed; /tmp/work_qwena1_continuum deleted after push (branch + PR safe on origin).

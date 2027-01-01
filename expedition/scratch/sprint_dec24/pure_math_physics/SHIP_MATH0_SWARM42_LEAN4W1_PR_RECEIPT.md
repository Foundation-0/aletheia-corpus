# Ship receipt: math0 Lean 4 Wave 1
PR URL: https://github.com/Foundation-0/math0/pull/618
PR number: 618
Branch: feat/2026-lean4-wave1-congruence-ramsey-gaussian-dim10
Commit SHA: ff621e4ea0c8727f19a59ad6ac0abadad2108ea8
Live PR: OPEN, base main, 15 files, head SHA matched, body byte parity PASS.
apros: README.md 0 failures and 0 warnings; local and live PR body 0 failures and 0 warnings.
Dimension verifier: PASS in all three modes, identical stdout, 0 B stderr.
Static verifier: PASS in all three modes, identical stdout, 0 B stderr.
Independent verifier: expected exit 1 in all three modes, `FAIL FileNotFoundError input error`, because references are omitted.
Static strict: expected exit 1, missing `OAI.DimensionTen.main_pair`; independent strict stops at the input diagnostic.
Parity modes: `-I -B`, `-I -O -B`, `-I -B -W error`; PYCACHE=0; refs absent.
Sanitization: zero host paths, campaign IDs, model or vendor names, and Unicode em or en dashes.
SHA256SUMS.txt: 14 of 14 digests OK, covering every other shipped file.
Lean build: not run, as instructed; all four modules remain `uncompiled_source` and `main_pair` remains open.

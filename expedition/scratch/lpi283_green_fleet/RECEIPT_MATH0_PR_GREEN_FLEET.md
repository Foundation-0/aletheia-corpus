# RECEIPT: math0 PR green fleet | 2026-12-22
- PR: https://github.com/Foundation-0/math0/pull/311 (branch feat/odd-girth-k5-frankl-efgw, base main, 10 files, no site/)
- Commit: 456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec
- R4 (-I -B, -I -O -B, -I -B -W error): all rc=0, stdout identical across modes, no stderr, zero __pycache__. stdout SHA-256: k5 verifier 61004cb2...cf142; independent k5 58e530a6...cfdc0; frankl db8eae19...f338b; efgw 5b703d43...ef52b (full hashes in PR body)
- Lean: FranklFrontierBounds.lean 4.37.1 rc=0, 0 sorry (check, fam_mem axiom-free; rest propext/Classical.choice/Quot.sound). SquareEnergyConesJoins.lean 4.36.0+Mathlib rc=0, 0 sorry, standard 3 axioms only (not empty).
- Counts: frankl 1490 checks 15/15 tampers; efgw 35576 checks 12/12 tampers; k5 10/10 tampers; cert SHA unchanged.
- Hygiene audit_hygiene.py on 3 dirs: rc=0, home=0 id=0 priv=0 dash=0 pyc=0
- Notes: worktree sparse (tmpfs full on full checkout); verifier renamed verify_erdos23_k5_4col.py -> verify_erdos23_k5.py (logic untouched); independent verifier default path made relative; Frankl README uses enumeration for empty-set fibre.
- Files (SHA-256):
  b54ed3183ff9a9fa8f75d072ae0c6476063f9467ae399302a26b0a82e8ab3c9a studies/efgw-square-energy-cones-joins/README.md
  0dcf17bea483122c1ef61175f29e1dba04f54e57a1f86c3e88ed5bc7b1570e2f studies/efgw-square-energy-cones-joins/SquareEnergyConesJoins.lean
  ef71a2886f6b1335ce6cc86ded430e7a622e38661523d33a55720903c5d7bc3b studies/efgw-square-energy-cones-joins/verify_efgw_cones_joins.py
  9486070a64a341defddc8e3dd96d457e83449d86e7f29a1ad37bd7678309179a studies/erdos23-odd-girth-11-k5/ERDOS23_K5_CERT.json
  8a840472f8151842a55836b6e28c9a0a0cc84f58ebb49fa5db339f1ca52bb2ab studies/erdos23-odd-girth-11-k5/README.md
  8c4524b915dd6b7e4d341af5b20bfa9f51bf52ed51caa3b1626998f4a3f83a41 studies/erdos23-odd-girth-11-k5/independent_verify_k5.py
  1be1d97e41640d656e652af84871602dadfe98955ea162bbad1db07b16c5a075 studies/erdos23-odd-girth-11-k5/verify_erdos23_k5.py
  dd854460d2dad80956d82eaabb18d47b70b55895e5046f00c3d797fcd1f06eff studies/union-closed-frontier-27-55/FranklFrontierBounds.lean
  b9e88a8cd11f66d0bd81ea02237dcf590d9ea50125034fe3f9f4d88f4569939c studies/union-closed-frontier-27-55/README.md
  8070a8b774ae1baf42fe24b80121a1571b50249c450e724e531fed99223fd84e studies/union-closed-frontier-27-55/verify_frankl_frontier.py

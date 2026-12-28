# NANO SHIP RECEIPT: symmetric matmul Z/F2 to Foundation-0/math0

- Source: scratch/sprint_dec24/astra_blitz_dec27/local31_matmul_additive_wave2/deliverable
- Source sha256sum -c SHA256SUMS: 21/21 OK (before copy and after cleanup), zero junk
- Target path studies/symmetric-matmul-z-f2/: confirmed absent on main before copy
- Clone: depth 1 into [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr74_math0_matmul_zf2 (deleted after use)
- Branch: study/symmetric-matmul-z-f2, pushed to origin
- Copy: full deliverable tree; sha256sum -c in target: 21/21 OK
- Staged: git status --short listed exactly 22 files (21 checksummed + SHA256SUMS), no junk
- Commit aad5389: author and committer shahid arifuddin <shahid@askaconsult.com>, no Co-Authored-By
- git archive HEAD:studies/symmetric-matmul-z-f2 extracted to /tmp/pr74_tree_check: 21/21 OK, then deleted
- PR body: /tmp/pr74_matmul_body.md, gate 0 failures 0 warnings (--dupes --strict)
- PR opened: Foundation-0/math0 #410
  https://github.com/Foundation-0/math0/pull/410
- Title: Add 15-product symmetric 3x3 matrix multiplication circuits over Z (47 additions) and F2 (44 additions)
- Live body read back to /tmp/pr74_matmul_live.md: gate 0 failures 0 warnings, footer present once
- CI: CodeQL pass, Analyze (actions) pass, Analyze (python) pass
- Cleanup: clone dir and /tmp/pr74_* removed; source re-verified 21/21 OK
- Figures verified against README.md/REPORT.md: 15 products; 47 additions / 115 nonzeros over Z;
  44 additions / 122 nonzeros over F2; 324 tensor coordinates; 4,096 binary pairs;
  C++17 + 3-mode Python oracles; Init-only Lean 4.37.1, 18 theorems, leanchecker --fresh -v Symmetric;
  global additive optimality open

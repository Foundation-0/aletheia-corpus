# Ship receipt: Trophy #3 analysis and physics PR

- PR URL: https://github.com/Foundation-0/math0/pull/620 (state: OPEN, confirmed live)
- PR number: 620
- Branch: feat/2026-trophy-analysis-physics-matching-entropy-forced-ns
- Commit SHA: afc66a0491c0903d2746bdbe967ac8955af3d9f1
- Destination: studies/2026-trophy-analysis-physics-matching-entropy-forced-ns/ (52 files: 50 sources + README.md + SHA256SUMS.txt)
- apros gate (--dupes --strict): README.md PASS 0 failures / 0 warnings; PR body PASS 0 failures / 0 warnings
- Verifier 1 (verify_trophy_analysis_physics.py): rc=0 in all 3 modes (-I -B, -I -O -B, -I -B -W error); stdout byte-identical across modes (sha256 6aa536476097bbd7..., 481 B); stderr 0 B; PYCACHE=0
- Verifier 2 (verify_trophy_analysis_physics_independent.py): rc=0 in all 3 modes; stdout byte-identical across modes (sha256 5af5b14bfa943111..., 871 B); stderr 0 B; PYCACHE=0
- Both run without any refs/ symlink; upstream reference checks skipped gracefully
- SHA256SUMS.txt: regenerated over 51 files (excludes itself); sha256sum -c passes 100% (51/51 OK)
- Leak scan: zero /home/ or /Users/ paths, zero campaign IDs, zero vendor names, zero em/en dashes in .md files
- Permissions: all files 644, dirs 755 (chmod -R u+rwX,go+rX,go-w)
- lake build not run, per instruction; delivery tagged uncompiled_source
- Note: source-side SHA256SUMS.txt had 2 stale entries (TROPHY_ANALYSIS_ADVERSARIAL_AUDIT.md, FORCED_TRANSPORT_ARGUMENT.md modified after the sums file was written); destination sums were regenerated from the shipped bytes and verify clean
- /tmp/ship_math0_trophy3 removed after PR URL confirmed live

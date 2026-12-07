# PEER S240 Silqing PR-ready receipt
- Repo/branch: Moissanite-Labs/silqing `feat/asymmetric-sensitivity-study-and-roadmap` @ `6312d22` (base `43f2b9e`), tree clean, NOT pushed.
- Study audit: docs/ASYMMETRIC_SENSITIVITY_STUDY.md already clean (0 internal IDs, 0 /home/ paths, 0 power/energy claims); no fixes needed.
- Added docs/SILQING_2_1_COMPACT_ROADMAP.md: 3-bit L0..L5, 8/6-bit v/o_proj (+BF16 loop W_o), 4-bit L18 PKM, shared tiered lm_head/embed; exact payload 9,087,170,088 B (2.7890 bpw) <= 9.5 GB; gates WT2<=+0.04, GSM8K<=+0.03, Passkey 40/40, bit-exact dequant, matched-byte null; silqing_arena.hpp + .slqw table + CPU/CUDA test plan.
- Added tests/test_asymmetric_allocation_spec.py: pure-Python Fraction accounting, study-arm oracle 8,304,163,644 B, 20 fail-closed probes blocked.
- README.md: 3-line pointer to study, roadmap, spec test.
- Verified: tests/test_silqing_cpu.py PASS (AVX-512 executed); spec test PASS under -I -B / -I -O -B / -I -B -W error; verify_silqing.py --check PASS; aletheia audit-check --safety-scan PASS (0 leaks, 0 pycache, 23 files).
- Commit: `git commit -s` 6312d22 "docs(study): add asymmetric sensitivity findings and Silqing-2.1-Compact roadmap" (4 files, +630).
- Next: human review, then push branch and open PR manually (no push/gh writes performed).

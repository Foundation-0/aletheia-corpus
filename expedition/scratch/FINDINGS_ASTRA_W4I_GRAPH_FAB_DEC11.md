# Graphene exact certificates · 11 December 2026
Checkout `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4i-graph-fab` on `feat/exact-graphene-chirality-cert`.
Commit `6000cafdb32dc07a1b59c7631bc0d6945266c3b6` off main `d669f233212ee0f2a7d59e60b0f3bdc9781f8a99`.
Inspected all refs and files. Only main, one README, no other calculations or notes. Zero issues or PRs.
CPU only, CUDA disabled. No pushes, PRs or Lean/Lake builds. Clean worktree.
For B=n²+nm+m² and dR=gcd(2n+m,n+2m), π²dt²/a²=B, cos²θ=(2n+m)²/(4B), Nhex=2B/dR.
Equal nearest hopping and periodic seam give zero ideal gap iff 3 divides n−m. Other residues have positive rational gap bounds.
Leading untwisted curvature gives γa²|cos(3θ)|/(4dt²) on that class. (9,3)→(18,6) quarters the gap. Armchairs stay gapless.
Parity gives Q=MᵀM nullity one and sublattice anticommutation. Hoppings (3,1,1) still give full gap 2.
One degree-preserving quarter-turn on the 4×4 torus creates 5–7–7–5, preserving (V,E,F,χ)=(32,48,16,0).
Frustration 0→2, rank Q 31→32, tr(A⁵) 0→20. Rotated 1/12<λmin(Q)<1/11 by minors and independent Newton traces.
An isolated defect on an infinite sheet has no uniform positive spectral bound.
Directional plate free→supported half-wave counts are 3→4 armchair and 2→3 zigzag. Stress and strain brackets are rational.
At 9/16 retained energy and Y=1,3/4,1/2 the Griffith stress ratios are 3/4,1,3/2. Topology alone cannot order them.
Armchair peak ratio 120 switches from wrinkling to exposed cleavage. Inputs are illustrative. No synthesis or strength validation.
Python, optimized C11 and ASan+UBSan C11 each accepted 63/63 and rejected 691/691 distinct mutants (412 scientific).
Three modes `-I -B`, `-I -O -B`, `-I -B -W error` gave byte-identical stdout. No sanitizer diagnostics or bare assertions.
Suite stdout SHA-256 `677912e8e9b9f0ca9bd8b64bbfe807ba46feee6fd3a1edc79f7b9cd9b8e34eae`.
Nine fixtures regenerated identically in all three modes. Additional release differential sweep passed 180 tubes and 180 plates.
Peak measured process RSS including compilers 72,816 KiB (<250 MiB). `sha256sum -c SHA256SUMS` passed 15/15.
SHA256SUMS SHA-256 `264414cf3ace1ed85516f31cd2d3384a84bba5da58d86af7fb2faf5587516e57`.
Replay with `python3 -I -B check.py` from the checkout. See `THEORY.md` for proofs and model limits.

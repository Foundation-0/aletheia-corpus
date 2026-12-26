# RECEIPT W18 QUANT FIX

- PR: https://github.com/Moissanite-Labs/quant/pull/205 (branch `circuit-aware-swiglu-l27-clipping`)
- New commit: `139033d` "Tighten Proposition 1 wording to the conditional quadratic-variance model" (author Ahraz Arifuddin), pushed
- Files touched: `experiments/circuit-aware-swiglu-l27-clipping-2026-12-20/README.md`, `experiments/circuit-aware-swiglu-l27-clipping-2026-12-20/verify_results.py`
- Change: removed cross-metric prose-KL vs arithmetic-accuracy ratio phrasing; barrier now stated as the exact conditional quadratic-variance model (17/8 = 2.125 equal-weight convexity factor; asymmetric (4,2) beats (3,3) iff w_v/w_g > 4)
- Verifier check 5 now tests: isolated 3->2-bit KL growth > 4x per bit, and G3_V3 KL below G4_V2 and G2_V4 on both models
- 3x R4 tests: `-I -B`, `-I -O -B`, `-I -B -W error` -> ALL CHECKS PASSED (21 checks) each, byte-identical output, rc=0
- Hygiene: 0 bare asserts (AST scan of run.py and verify_results.py), 0 internal IDs (W18-/LPI-/SOP-/CS-/EXP-Q), 0 /home/ paths, 0 WEIGHTS= hits, 0 stale siliquant/transverse-interp URLs
- AlphaXiv link included: https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25 (README Reference section + PR description)
- Repo links use Moissanite-Labs/quant and Moissanite-Labs/interp; PR #205 description updated via `gh pr edit 205`

# SUMMARY — `Foundation-0/math0` PR #274 (study: davenport-cube-tiling-peak)
Author `@zero-aska` · OPEN (not draft) · 1 commit `67e496d3` · 11 files (+1798) · 0 comments/reviews · head `studies/davenport-cube-tiling-peak`.
Verdict: **PASS / high-quality, honest, machine-checked study**; recommend collaborative comment, no blocking findings.
Replay: `SHA256SUMS` 9/9 OK; PR `verify.py` 3-mode byte-identical (`cc01ecad…872a0`), `checks=2681`; Lean 4.36.0 `lake build` clean (0 warn/err), `leanchecker --fresh` exit 0, all 8 headline theorems on allowed axioms; no `sorry`/`axiom`/`native_decide`/`unsafe`.
Independent oracle: `verify_pr274.py` (fresh int/Fraction-only code, 0 asserts/floats, 529 lines) — 3-mode byte-identical SHA-256 `f57d7c29…30d41`, `checks=5186`. Confirms peak, below-peak, cliff (all 6 finite cases), left neighbour, rank-one equality, cliff arithmetic (`R≤10,m≤60`), definition equivalence to digit map, and explicit cube tiling for `(m,R)=(2,1),(2,2),(3,2),(2,3),(4,2)`.
Copy check: PR Lean lines 51–190 are byte-for-byte PR #251 lines 2–141; family disjointness from `#251` is correct.
Deeper extensions (independently verified):
- Cliff radius rank 2: `n=m^3+r, q=m^2` stays cliffed for **1≤r≤m−1** and breaks exactly at **r=m** (m=2,3,4,5). Sharpens FUTURE Q6 (`n=mt+r`).
- Post-tiling values `μ(m^3+1,3)=3,8,14,23,32` for m=2..6; rank-3 left `μ(15,4)=5`, `μ(80,4)=22`; rank-4 cliff `μ(33,5)=11`.
- Peak/neighbour tables and rank-one/rank-two exact μ tables recorded in report.
Prior art (N0/N1/N2): odd-`m` peak tiling = Qureshi–Costa arXiv:1512.05908 Cor. 4.9 (N0, correctly cited; mapping `t=m, n_QC=R+1`). Even-`m` tiling, Davenport reading, cliff, and rank-2 left neighbour: N1 (no exact prior match in targeted search; cliff not claimed new by author). Overlap with `math0#270` commit `3fe04486` is acknowledged (hand proofs already there); `#274` adds standalone study, Lean formalization, verifier, CI. No overlap with `#211`, `continuum#90`, `openai/math#10`.
SOP-19: 4/7 pillars hit (`pure_math_formal` 4, `optimization_quantization` 2, `architecture_silicon` 1, `historical_heritage` 1); top RAG hit Geometry-of-numbers certificates; no duplicate theorem.
SOP-27 peel: T1 search≠proof; T2 cliff is counting/exponent obstruction not Hajós geometry (and volume bound slack at `n=m^{R+1}+1`); T3 volume bound not sole obstruction; T4 rank-one equality non-extrapolable; Lean `rigid` replaces hand Step 1 (hand window count only hand-checked, disclosed).
Follow-up strikes: prove cliff-radius theorem (kill `m=6`); Lean rank-one remark; add r<m table to FUTURE; label rank-two free-q rule as conjecture (m=6 kill clears; prior audit to m=9); tighten Qureshi–Costa statement.
Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr274/`: `REPORT_PR274.md`, `SUMMARY_PR274.md`, `COMMENT_PR274.md`, `verify_pr274.py`, `interpose_pr274.json`, `r4_parity/`. Checkout removed.

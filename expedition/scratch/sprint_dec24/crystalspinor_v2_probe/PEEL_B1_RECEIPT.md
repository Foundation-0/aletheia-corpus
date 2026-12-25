# CrystalSpinor v2 B1 peel receipt (SOP-25 x SOP-27)

- B1 KILL is a `0.17σ` harness artifact: balanced `78` vs delta floor `80` of `768`, `z² = 1536/54431`.
- T4 split: TRUE_OBSTRUCTION (repeated-collinear writes) / FALSE_BEDROCK_SUSPECT (distinct-address memory).
- Exact-ℚ oracle `verify_b1_peel_q.py`: 10 groups / 142 checks / 0 failures, 3-mode byte-identical stdout.
- `verify_b1_peel_q.py` sha256 `e98a50aa31e0939d1b6361df07469f33be3496834d5889bee34fd92634eb0224`.
- Stdout sha256 `cdeba56e46b267d3c9d6f4ccdc24c6336d6548a7273fdb797a305bf10f95064a`.
- A3 PASS (0 prefix leakage), fp_loss+BoundedLLG PASS (3/3 seeds), B1 KILL (regime mismatch).
- T2: delta==balanced (orthogonal-distinct); balanced>delta on distinct-correlated by `g·s(1−s)ρ²`.
- T3: delta>balanced on repeated-correlated by `g(1−s)(1−ρ²)`; mult-m first-address `g·s^(m−1)` vs `g`.
- R8 = `1732076671/2147483648` exact (hard overwrite, 8 orthogonal keys, 16 labels).
- Q1.15 0 active VJPs = missing STE through output round/clamp (not a B1 defect).
- Same-pair repeat amplifies identically `g(2−g)` for delta and balanced (no attenuation bug).
- GO: ship `A3 + fp_loss + BoundedLLG` decoupled. NO-GO: `B1` as a recall win.

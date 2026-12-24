# Caccetta-Haggkvist Directed Triangle Constant: C_96a < 423/1250 = 0.3384

Pure Python standard-library zero-float exact rational order-6 flag-algebra
certificate establishing `C_96a < 423/1250 = 0.3384` (using the published
`[CKLS2015]` feedback-arc bound `beta = 1077/1250 = 0.8616`), improving on
`[NW2026-96a]` (`0.33841*`) by `-1.0e-5` and on `[Xia2026b]` (`0.3385*`) by
`-1.0e-4`.

## Mathematical Method

Builds on Xiang's exact-rational globally affine-monotone order-6 flag-algebra
framework (`[Xia2026b]`, 6,583 unlabelled 6-vertex triangle-free oriented
graphs):
- Keeps all 43 exact integer Cholesky PSD blocks, all 242 active CKLS AM-GM
  cones, all 699 order-5 induction weights, and the `[CKLS2015]` constant
  `beta = 1077/1250` unchanged.
- Jointly re-optimizes all 1,429 unconstrained signed out-regularity
  multipliers (`out_reg_b`) and the 4,549 nonnegative order-6 induction
  weights (`lin_f6_nz`, 482 active) via interior-point LP with all 6,583
  negative-slope constraints enforced, then rounds to exact integers.
- Pure-stdlib exact integer/Fraction verification (`0` AST float violations)
  confirms:
  - 43/43 PSD blocks pass exact `LDL^T` + Sylvester positive-definiteness;
  - 242/242 active CKLS cones pass exact integer `4*p*w >= mu^2`;
  - 3/3 adversarial out-regular graphons (`iter-C4`, `G8^wt`, `iter-G5`)
    satisfy all 1,429 out-regularity equations identically (`== 0`),
    `F(c_g, r_g) >= 0`, and `F(c*, r_g) < 0`;
  - All 6,583 graphs satisfy `F(423/1250, H) < 0` (`max = -0.01610254` at
    `H_5372`) and `F'(c, H) < 0` (`max = -0.01388889` at `H_4921`), hence
    `F(c, H) < 0` for all `c >= 423/1250`.

## Verification

```bash
python3 -W error verify_c96a.py
```

Passes `ast-zero-float-check.py` (0 violations) and rejects all 6/6
planted-error negative controls.

# Track S218 (`EXP-Q104b`) Stage-1 Report: Pure-`Init` Lean `4.36.0` & Pure-`Q` `MesaNet` + `2-DCA` + Pillar 3 Bridges

- **Decision:** `PROMOTE_TO_STAGE2` (`KG-1..KG-4`: `PASS/PASS/PASS/PASS`)
- **PREREGISTRATION SHA-256:** `271d81f409d8bb00c4b2d13cdd60997ad0d6896e3478ae371c2e5f47a7ae0fbe` | **Smith Priority (`Q`):** `8019/1750` | **Oracle:** `exact`
- **Lean `4.36.0` Kernel (`MesaNetAnd2DCA`):** `20/20` theorems verified with `packages = []`, `0` external imports, `0` axioms (`Classical.choice = propext = Quot.sound = sorryAx = 0`), `VerifyAxioms RC=0`, `leanchecker --fresh RC=0`.

## Pillar 1: `MesaNet` Exact SPD/CG & `fla-org` Bug Witnesses

- **Exact CG (`<= n` termination, orthogonal `r`, `A`-conjugate `p`, strict `phi2` descent):** verified across `n in [2, 3, 4, 6, 8, 12, 16]` (`r_final_sq = 0/1`).
- **Bug-1 (`fixed-30` & bimodal `16`-head `32x32`):** `n=4` (`k=2`) `rel_sq = 272301183/226686622` > `1/100000000`; `n=32` (`k=30`) `rel_sq = 5101231508335516506984415429003/312884164917861472849175151022848` > `1/100000000`; `16`-head bimodal adaptive stopping reduces mean CG steps `30 -> 59/8` (`240/59`x cut >= `2/1`).
- **Bug-2 (`BF16-store`):** `H_exact` `det = 1795/65536` (SPD) breaks under IEEE-754 RNE `BF16` to `det = -1/4096` (caught by exact `LDLT` guard); `bf16(bf16(64+1/4)+1/4) = 64/1`; `A_2` `10`-step `BF16` reports `||r||^2 = 2153/262144` while true residual stagnates at `93433/4096` (> `3 * ||q||^2`).
- **Bug-3 (`no-cap` & screaming `b_gamma = 399/400`):** singular `Lambda = 0` rejected; at `t = 2000` outer-products, uncapped `kappa = 8001/1` vs capped `floor(kappa) = 1590 < 1601/1`.

## Pillar 2: `2-DCA` Eckart-Young Obstructions, `GRN`, `Lemma C.1` & `k-DCA`

- **Eckart-Young & Orthogonal Attention (`H_4`, `H_16`, `V_4`):** Frobenius invariance exact on `n in [4, 8, 16]`; `H_4` rank floors `{'1': '3/1', '2': '2/1'}`; Vandermonde `V_4` exact rational inverse verified (`V_4^-1 V_4 = I_4`).
- **GRN & `Lemma C.1` & `k-DCA`:** `GRN-v3` squared risk factor `64/25` < `4/1`; `Lemma C.1` effective ranks `[(16,10,4)->157/16, (64,40,8)->1273/32, (512,256,24)->65467/256]`; `k-DCA` (`k=2`) achieves `4` stack slots (`6/1x` layer compression across `T=24`).

## Pillar 3: Cross-Pollination Bridges (`S207`, `S204`, `S155`, `S202`, `Weft`, `Al-Kashi`)

- **`S207`/`S204` Bridges:** `CUES` whitened Gram quadratic optimality `-481/40 < -83/20`; `S204` 1-cochain `sum_H = 2973/128` and convex `1/16`-floored `ActGram-EF` SPD.
- **`S155` `S_fast` vs `MesaNet` & `CayleySU2`:** 2-step collinear coefficient `21/80` vs exact `MesaNet` `38/43`; `CayleySU2` unitarity `1/1` with commutator squared norm `249856/117649` > `0`.
- **`BF16`/`FP32`, `S202`, `Weft`, `Al-Kashi`:** `BF16` ULP*kappa `1601/128` > `1` vs `FP32` `1601/8388608` < `1/5000`; `S202` `U8U8` safe limit `n = 33025` (`2147450625 <= 2^31-1`); `GF(2^61-1)` Freivalds bit-flip detection verified; `Weft` quaternion rollback drift `0/1`; `Al-Kashi` `L^2 = 1/390625` vs `A_2` CG residual spike `2/1 -> 6272/81 -> 0/1`.

## R5 Negative Controls (`24/24` Killed)

- All `24/24` preregistered deep semantic R5 controls failed closed deterministically.

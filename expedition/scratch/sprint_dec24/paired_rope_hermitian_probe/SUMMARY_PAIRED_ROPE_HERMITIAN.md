# Receipt: Paired-RoPE Hermitian Lift (`U(1)`-Invariant Bilinear Binding)

- **Verdict:** **`PASS`** (`TOTAL_CHECKS=419`: `337` exact `fractions.Fraction` proofs + `82` factorial/counterfactual/fault checks; `6/6` planted faults caught).
- **Script:** `scratch/sprint_dec24/paired_rope_hermitian_probe/verify_paired_rope_hermitian.py` (`sha256=5dbcc16e7de6acab...`, pure stdlib Python, `0` bare `assert`s, `CUDA_VISIBLE_DEVICES=""`).
- **3-Mode R4 Verification (`-I -B`, `-I -O -B`, `-I -B -W error`):** Byte-identical stdout `sha256=475b64722694c486f933cf1ca99ec366d360af8b743fc8f622ae6d54f89e5ac2`.

## Live XOR Accuracy & Position Drift (16 episodes, seed 17, `d=64`, original `GAMMA=(0.25,0.70,0.96)`, RoPE ON unless noted)

| Variant | `2x2` (`t=4095`) | `4x4` (`t=4095`) | `8x8` (`t=4095`) | `8x8` (`t=1e6`, no-decay) | Max Drift `t=4095 / 1e6` |
|---|---:|---:|---:|---:|---:|
| `linear_rope` | `46.88%` | `26.56%` | `14.06%` | `12.50%` | `9.54e-1 / 8.24e-1` |
| `naive_roll_rope` | `48.44%` | `32.03%` | `16.41%` | `11.13%` | `8.18e-1 / 8.45e-1` |
| `naive_roll_nope` | `100.00%` | `100.00%` | `100.00%` | `100.00%` | `0 / 0` |
| `hermitian_pair4_rope` (`32` feats) | `100.00%` | `100.00%` | `79.39%` | `79.39%` | `2.22e-16 / 2.22e-16` |
| `hermitian_sym_only_rope` (`16` `s_r`) | `100.00%` | `99.61%` | `46.00%` | `46.00%` | `2.22e-16 / 2.22e-16` |
| `hermitian_anti_only_rope` (`16` `a_r`) | `100.00%` | `100.00%` | `45.41%` | `45.61%` | `2.22e-16 / 2.22e-16` |
| **`hermitian_group8_64_rope` (`64` feats, RoPE ON)** | **`100.00%`** | **`100.00%`** | **`100.00%`** | **`100.00%`** | **`2.22e-16 / 2.22e-16`** |

## Counterfactuals & Planted Faults
- **Decoys (`8x8` `hermitian_group8_64_rope`):** `deranged = 0.00%`, `cross_episode = 0.78%`, `shuffle = 13.38%` (analytic `1/8 = 12.5%`).
- **Marginal-matched non-XOR Latin squares (`Z_4` vs `Z_2^2`, `Z_8` vs `Z_2^3`):** `own = 100.0%`, `leak = 0.0%`, `separation = 100.0%`; cross-table matches exact cell agreement (`75.0%` at `n=4`, `56.25%` at `n=8`), while linear collapses (`26.56/25.39%`, `14.06/14.45%`).
- **Graded `2x2` intercalate swaps:** `1` swap matches exact `1 - 4/m` (`75.0%` at `n=4`, `93.75%` at `n=8`); `2` swaps matches exact `1 - 8/m` (`50.0%`, `87.5%`).
- **Planted faults (`6/6` detected):** untied frequencies (`100% -> 18.26%`, drift `1.389`), linear-only (`14.06%`), query chirality flip (`anti_only 45.41% -> 0.78%`, `pair4 79.39% -> 14.55%`), scaled RoPE (`raw_drift = 2.24e-3`), wrong-episode basis (`12.01%`), 2-swap ceiling mismatch (`87.5% != 93.75%`).
- **Note:** At `t = 1,000,000` *with* `gamma = 0.96`, exponential decay underflows (`0.96^{1e6} = 0`), yielding `0.00%`; without decay (`far_nd`), exact invariance holds to `2.22e-16` at `t = 1,000,000`.

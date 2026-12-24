# W34 Tidepool v2.6d Multi-Seed Matched-Step (`max_steps=2000`, `r_B=16`, seeds=[23901, 23902, 23903])
- Generated: `2026-12-21T21:23:35Z` | Metric keys: `['R_ret_excess', 'R_ret_excess_same_gradient', 'R_ret_null_same_gradient', 'R_ret_raw', 'columns', 'eval_sites', 'gradient_norm2', 'max_wt_b_fro', 'ngram_step', 'obd', 'projected_norm2', 'rank', 'sites_per_s', 'suffix_bpb', 'twin', 'wall_ns', 'wall_sites_per_s', 'wt_b_fro']`

| Arm | Params | Wall(s) mean | suffix_bpb (mean +/- std) | Per-Seed suffix_bpb | R_ret_raw mean | max_wt_b_frob |
|---|---:|---:|---|---|---:|---:|
| v25_clean | 328400 | 67.98 | - | `-` | - | - |
| v26d_orth | 331472 | 82.03 | - | `-` | - | - |
| v26d_rand_null | 328400 | 73.09 | - | `-` | - | - |

## Paired Per-Seed BPB Deltas (negative = first arm better)
- `suffix_bpb: v26d_orth - v25_clean`: mean=`-0.043970` std=`0.054506` diffs=`[-0.069588, -0.080947, 0.018626]` all_seeds_win=`False`
- `suffix_bpb: v26d_rand_null - v25_clean`: mean=`-0.035461` std=`0.078822` diffs=`[-0.063, -0.09682, 0.053436]` all_seeds_win=`False`
- `suffix_bpb: v26d_orth - v26d_rand_null`: mean=`-0.008508` std=`0.025396` diffs=`[-0.006588, 0.015873, -0.03481]` all_seeds_win=`False`

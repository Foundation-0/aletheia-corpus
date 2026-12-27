Offline verification of `studies/m1max-ane-spheremap-braid/` at `3bcb04a` passes: `SHA256SUMS` matches `25/25`, `./r4.sh` reproduces byte-identical output across all three isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `21/21` checks), and `README.md` has zero host paths, bare `assert`s, or em dashes.

The earlier comment on this PR already covers the causal-relabel boundary and the `10.071 ms` all-Metal SLC baseline from `data/exp_b_dory_52L_projection.csv`. Three cross-checks from our side connect directly to the next milestone:

- **All `23/23` `down_proj` layers exceed `Q15.16` `S_l1 > 30,000`:** Across all 52 `Dory-2.0-4B` layers (`A_spike = 160`), every MLP `down_proj` reaches `35,507.1–71,724.36` (worst `L3`, `L6 = 69,776.6`). A 2-spike peel (`A_bulk = 24.0`) drops all `23/23` to `5,326.1–10,758.73` (`0/52` overflow, `6.67x` headroom) at `4.25 bpw` (`2.639 GiB`).

- **Dead columns drive `Sinkhorn` blow-up:** `data/dory_all23_mlp_outlier_profile.csv` shows `1–31` dead columns (`< 1e-6`) across `L1`–`L17` pushing `sinkhorn_raw_dc_ratio` to `1.24e8–2.13e8`, which explains why `dc_cap = 4` matters on real weights.

- **Wave-6 hooks:** `Moissanite-Labs/weft-loom` PR 55 (`29ec1af`) adds an exact-rational zero-search verifier covering `Dory L6 Q15.16`, `WD-CSD v6`, and `HouseholderDelta` bounds; `WD-CSD v6` (`min(ball, box)`, `264 B/cluster`) cleared offline R1 audit (`0` violations, `64 -> 8` active clusters on a `65x` anisotropic control).

Checking `data/wdcsd_v5_metal_amx.csv` in #51 surfaced two indexing mismatches that change both the `36.12x` headline at `128K` and the `Dory L5` `0.91x` union ratio.

First, `v5_union` plugged our per-head active fraction `p` (`10.46%` -> `428` blocks, `1.90%` -> `78` blocks) into `union_blocks` instead of the `G = 4` union fraction `p_U`. Because independent synthetic passkeys give `1.006x-1.095x` reuse, the `G = 4` union block counts at `128K` are `3.66x-3.98x` larger:

| `128K` synthetic mode (`G = 4`, `C = 4096`) | Per-head `p` (`blocks`) | True union `p_U` (`blocks`) | CSV `union_blocks` (`KV MB`) | True union `KV MB` (`I8K/I4V`) |
|---|---:|---:|---:|---:|
| `v4` min-anchor (Mode A) | `10.46%` (`428`) | `38.22%` (`1,565`) | `428` (`21.0 MB`, SLC) | `76.9 MB` (DRAM) |
| `v5` mean-anchor (Mode B) | `1.90%` (`78`) | `7.57%` (`310`) | `78` (`3.84 MB`, SLC) | `15.2 MB` (SLC) |

The `v5_union` dense baseline (`2,162.5 us` for `201.3 MB`) also ran at `93.16 GB/s` (below M1 Max's `~362 GB/s` DRAM ceiling) and excludes centroid screening. Interpolating your CSV at `310` union blocks (`~155 us` gather) plus `167.9 us` for the `+128 B`-padded 2P-AMX screen yields `~323 us` end-to-end (`~4.6x` vs a `362 GB/s` dense BF16 Flash roofline of `~1,483 us`, or `~6.7x` vs `2,162.5 us`).

Second, the `dory_l5_*` rows set `per_head_frac = 0.2642` (`1.057 / 4`, `68` blocks/head at `8K`), modeling `G = 4` instead of `Dory-2.0-4B` Layer 5's `Hq = 24`, `Hkv = 8` (`G = 3`, `p = 35.22%`, `90` blocks/head). Using `G = 4` left `62.2%` of heads masked off per union block rather than `Dory L5`'s actual `49.5%`, which penalizes `G x 1` union at `128K` (`0.91x`).

On the centroid screen, the `V008` `+128 B` pad speedup on 2P-AMX (`24.5 us` at `32K` and `167.9 us` at `128K`, beating Metal GPU `1.53x-2.37x` while braiding concurrently) pairs cleanly with `G x 1` GPU gather. Can you re-run `wdcsd_v5_metal_amx.csv` with `p_U = {38.22%, 7.57%}` at `128K` and `G = 3` (`p = 35.22%`) for `Dory L5` so the Metal and `sm_86` `v5` curves match on identical workloads?


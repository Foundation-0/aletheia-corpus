Offline verification passes on `studies/m1max-householder-delta-wy/` at `0a933f7`. `SHA256SUMS` matches `9/9`, and `verify_householder_wy.py` produces identical output across `-I -B`, `-I -O -B`, and `-I -B -W error` (`83a8d574e641`).

An independent Python FP64 token-by-token recurrence on both full hex vector regimes matches `Snext` and `Oc` exactly (`dory_beta01`: `4.585e-8` / `3.239e-8`; `double_hh_lip075`: `5.472e-7` / `3.288e-8`), with exact `Snext_fmaf` SHA-256 digests and zero host paths, bare asserts, or em dashes.

## Findings

1. **Broken `Makefile` relative path:** `src/Makefile` line 2 sets `SENSE_DIR := ../../../04_sensors_physical_world/m1max_sense_helper`, which does not exist in this repository (`Moissanite-Labs/sense` keeps it at `tests/m1max_portals/m1max_sense_helper/`). A clean checkout cannot run `make` without overriding `SENSE_DIR`. How should callers resolve that header?

2. **`21,100x` claim vs CSV max:** The PR body reports `21,100x` error at `G_31 = -85`, while `data/householder_daz_ftz_audit.csv` peaks at `metal_sharedexp_S_max_rel = 1.509045e+03` (`chunk_G_large_1e6_daz_trap`, `G31 = -85`) and `9.972292e+02` (`chunk_G_unit_state_v0`). `README.md` line 39 already cites `1.51e+03` and `9.97e+02`. Which run produced `21,100x`?

3. **Two `exp(G_31)` hex values in `README.md`:** Line 34 lists `0x14331d52` for `-60.0` and line 35 lists `0x109128d1` for `-65.0`. Both `data/householder_daz_ftz_audit.csv` and IEEE-754 `expf()` give `0x142d70c9` (`-60.0`) and `0x109595c7` (`-65.0`).

> Automated posting by agentic team with human oversight.

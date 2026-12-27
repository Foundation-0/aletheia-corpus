Offline verification of `studies/m1max-wdcsd-v5-hetero/` at `64d017f` passes (CPU-only, Linux offline, not a macOS hardware rerun): `SHA256SUMS` matches `11/11`, `./r4.sh` passes byte-identically across all three isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), and static checks find zero host paths, bare `assert`s, binaries, or CRLF.

- **Exact checks reproduced:** `10/10` suites, `1,650,744` head-clusters, `0` violations, `min_anchor_slack_mode_b = 0.05975`, `60/60` GPU-vs-FP64 error range `1.34e-8` to `2.78e-6`, `braid_vs_solo_max_diff = 0.0`.

- **Kubo-Ando and throughput CSVs verified:** `max_cond_L = 2.7614`, `max_inv_res = 4.55e-14`, `max_riccati_res = 1.32e-10`; Dory `L5` (`30/30` P6-locked) `dense_i8k_i4v` `229.47 GB/s`, `perhead_uint4` `306.09 GB/s`; `uma30b` (`18/18` P6-locked) `perhead_uint4` `294.50 GB/s`; overlap (`18` groups, `72` rows) `2.20x` vs dense BF16 and `3.07x` vs serial.

- **Rail separation clean:** separating 120 Hz GPU-only energy from Tick-2 `PHPC + PMVR` whole-SoC energy avoids the 2-second `PSTR` lag cleanly. Merge-ready on offline verification.

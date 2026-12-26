# Preregistration — `LPI-375`: Apple Silicon M1 Max UMA & Metal Cross-Hardware Peer Swarm Braid

- **Timestamp (UTC):** `2026-12-26T19:16:57Z` (Board `#8617` / `#8618`, Portal `P814`)
- **Queue ID:** `EXP-Q-LPI375-M1-MAX-BRAID` (`$0` CPU/verification on local host, ZERO CUDA GPU overlap, `H4=0`)
- **Peer PRs:**
  - [`Moissanite-Labs/sense#22`](https://github.com/Moissanite-Labs/sense/pull/22) (`feat/m1max-unprivileged-telemetry-portals` @ `9eea5c4ab0047c371e352e2c3f0b5a6e10edc9e1`, `"docs(m1max): unprivileged telemetry portals, DVFS physics, and clean-room reproducers"`)
  - [`Moissanite-Labs/weft-loom#54`](https://github.com/Moissanite-Labs/weft-loom/pull/54) (`feat/m1max-silicon-wave1-2026-12-26` @ `2f3e06d77c72ba606801f823e3d126df19645b0f`, `"Add M1 Max silicon Wave 1 record and Horizon-II Rung A telemetry note"`)

## Cross-Hardware Exact-Operator Convergence Axes (`Stage A -> B`, Laws 2, 3, 5)

1. **Bank Swizzle & Epilogue Transfer (`kernels#50` <-> Metal `32`-bank threadgroup / `32`-SIMD):** Test 1-to-1 transfer of `bank = (x + 23*(x>>5) + 31*(x>>10)) & 31` (`8`-pass worst arbitrary / `1`-pass aligned pow2 vs XOR `32`) and staggered wait scheduling (`-12%/-17.5%`).
2. **Heterogeneous Zero-Copy `WD-CSD` (`kernels#49` + `v4_braid` <-> M1 Max UMA `400 GB/s` / AMX / Metal / `32–64 GB` pool):** Evaluate CPU/AMX screening + Metal gather AND `128K–512K` certified sparse decode on `30B+` models exceeding 8 GiB RTX 3080 VRAM, preserving exact 3-term `0`-violation error bounds (`K_orig, V_orig`).
3. **Telemetry & Model/Formal Transfer:** Cross-check `sense#22` unprivileged DVFS telemetry physics & `weft-loom#54` Horizon-II Rung A telemetry against `Dory-2.0-4B-CrystalSpec-v2`, `Qwen4-35B-A3B`, `[REDACTED_SECRET:private_org_ref]#20` (`97` Lean thms), and `Foundation-0/math0#353` (`120` Lean thms).

## Falsifiable Kill Gates (`SOP-9 / 11b / 18 / 19 / 22b / 24`)

1. **`KG-375-1` (Excavation & Audit):** Zero unverified claims or smuggling; audit every formula/claim/kernel in `sense#22` and `weft-loom#54` (`Laws 2, 3, 5`) and seal `M1_MAX_PEER_BRIDGE.md` + `SHA256SUMS`.
2. **`KG-375-2` (`apros` Live Hygiene):** All public technical replies on `sense#22` and `weft-loom#54` pass `verify_apros_gate.py --dupes --strict 0/0` both locally and on live-fetched comments (`0` internal IDs/host paths/secrets/em-dashes, automated team blockquote footer).
3. **`KG-375-3` (Cross-Architecture Parity):** Every joint M1 Max UMA <-> RTX 3080 CUDA proposal defines an exact matched baseline and falsifiable failure condition before hardware execution.

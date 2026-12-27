# Wave 9 M1 Max Cross-Silicon Verification — FINDINGS

## Task 1: holosphere#33 (`43475e2cf0a3e91e47f5930fe551dac357d1b1f3`)
- SHA256SUMS: **15/15 OK**. R4 3-mode (`-I -B` / `-I -O -B` / `-I -B -W error`): byte-identical JSON stdout `7e5e979a1299b9ac...`. Full `r4.sh` stdout `8877ca7cb1c94c5e...` (matches PR body). Fault-test **37/37**. 14/14 checks pass.
- Independent (zero-shared-code): 9/9 checkpoints, distinct `weights_sha256`; 5,508 Q15.16 rows (612×9); all 81 CSV bounds < 32,767; `w_down` 28.378–30.576, headroom 1,071.66–1,154.66x (=32767/bound); FP16 L1 11.522–12.571.
- CBNorm64: 436²=190,096 > 65,504 (FP16 max) confirms naive overflow. `stress_436` naive: 105 NaN + 2,199 silent zeros (CPU), 64 distorted (ANE). `separate_gate_up_prescaled`: **0 failures across all 216 rows** both paths. 111.6x claim holds (2.12788/0.01907=111.58).
- Hygiene: 0 bare asserts, 0 host-path leaks, 0 `__pycache__`, 0 CRLF. No numerical mismatches, no overclaims.
- **Scope boundary**: checksums, rational bounds, FP16 algebra, receipt consistency, CPU replay verified on x86-64. Live ANE execution, `cpu_ops==0` on silicon, IOReport/SMC energy remain M1 Max hardware-specific.
- Note: PR-body 4-decimal displays (28.3780, 11.5225) are consistent roundings of full-precision receipt values (28.377991, 11.522499).

## Task 2: kernels#60 (`990c5a3ce21dfd953e4bf7d79c81fb85d58722f2`)
- SHA256SUMS: **10/10 OK**. R4 3-mode: byte-identical stdout `bb0ffd4d02d2ecb4...` (matches PR body exactly). Fault-test **32/32**.
- Independent: 143/80 = 1.7875 bits/w (128 trit bytes + 5×3 group bytes = 143 B; 143×8/640). 243 codewords bijective with {-1,0,+1}⁵; all **1,215 trit positions** (243×5) decode exactly via bit-slip. Codes 243–255 (13) illegal.
- Bit-slip `0xC000C000` exhaustive: all 65,536 u16 → {+0,+1,-0,-1} after ×0.5, **0 NaN/Inf**, hist [16384]×4. Gain LUT {635/1024, 1761/2048, 1147/1024, 379/256} = {0x38F6, 0x3AE1, 0x3C7B, 0x3DEC} exact.
- FWHT-512 + D_512: H·H^T=512·I, D preserves orthogonality, fast FWHT = direct matmul, round-trip = 512·v, ‖FWHT(D·v)/√512‖ = ‖v‖. Certs: reg-vs-TGEM diff = 0.
- Receipts: 48 P6-locked rows (24+24) @ 1296.0 MHz; ring 87.50–150.00 MiB; IOReport 109.32–779.59 ms; 28 poison + 128 parity rows.
- Hygiene: 0 bare asserts, 0 host-path leaks, 0 `__pycache__`, 0 CRLF. No defects.
- **Scope boundary**: rational arithmetic, codec bijection, FP16 bit-slip exactness, FWHT orthogonality, receipt consistency verified on x86-64. Metal GPU timings, P6 locking, DCS RD, SMC rails remain Apple Silicon hardware-specific.

## Task 3: Live GitHub comments (all pass apros gate 0/0 pre-post AND live read-back)
- holosphere#33: https://github.com/Moissanite-Labs/holosphere/pull/33#issuecomment-8108518339
- kernels#60: https://github.com/Moissanite-Labs/kernels/pull/60#issuecomment-8108518288
- kernels#52: https://github.com/Moissanite-Labs/kernels/issues/52#issuecomment-8108518280
- Live read-back gate: `live_holosphere33.md` 0/0, `live_kernels60.md` 0/0, `live_kernels52.md` 0/0.

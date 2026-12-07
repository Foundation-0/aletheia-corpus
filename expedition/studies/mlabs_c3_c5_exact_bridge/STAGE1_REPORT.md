# Stage-1 Verification Report — Moissanite-Labs Convergence C3 + C5 Exact Bridge

- **Schema:** `mlabs_c3_c5_bridge.stage1_verdict.v1`
- **Verification Mode:** `live_lean_verified`
- **Overall Pass:** `True`
- **Payload SHA-256:** `441ac4da0e8a9432a4ba0479e2d35586738201eb7e0a4dda5015f52c50ee0ba7`
- **Lean 4.36.0 Static Pure-Init:** `280` public theorems, `packages = []`, `0` forbidden tokens (`KG4 = True`)
- **Lean 4.36.0 Live Kernel Replay:** PASS (`lake build -R RC=0`, `-DwarningAsError=true RC=0`, `VerifyAxioms.lean` `280/280` exact theorem-name literal `[]` 0-axiom match, `lake env leanchecker --fresh MLabsC3C5Bridge RC=0`)
- **R5 Falsification Controls:** `16/16` caught (`0` survivors)

## Convergence C5 — Unified Finite-Mantissa Exactness Cliffs

- Parametrized `cliff_exact_iff` + `cliff_failure_witness` verified for `p in {4,7,8,11,24,53}`.
- IEEE-754 `binary64` (`p=53`): `W_max = 64` exact (`9002801208229888 <= 2^53`), `W_max = 65` drops 1 ULP (`9072036617912321 -> 9072036617912320`).
- BF16 `scale-256` (`p=8`): `(256+1)+1 -> 256 != 258`.
- BF16 `g = 511/512` carry-scan simulation (`512` steps): frozen at `512/512` (`> 170%` error = `True`; tie-to-even `509 -> 508`, `g=510/512` decays to `508/512`); `g = 511/512` exact in FP32 (`f=23`) = `True`.
- `INT8` MXU (derived from explicit `Block-H2`, `WHT_8`, `H_4`): `Block-H2` `78 <= 127` vs `WHT_8` `156 > 127`; `Block-H4` VNNI `28 <= 127`.
- `[16, 11, 4]` SECDED exhaustive over all `2048` codewords: `2048/2048` clean, `32768/32768` SEC, `245760/245760` DED; folded upper parity `48/48` (`0/48` LSB).
- `U_64 = (1/8)(H_4 (x) Had.16.3)`: exact `U_64 U_64^T = I_64` (`max_err = 0`); `BW_16^int` vs `Lambda_A(RM(1,4))` `Q_16` split (`1/2` vs `1/1`).

## Convergence C3 — Unified Schur / Farkas / Krein Obstruction Game

- 2x2 Schur sweep (`80` triples): `31` PSD, `34` indefinite, `15` range-inclusion failures.
- 3x3 Hermitian `Z[i]` Schur complement: `det(S) = 76`, `real6_inertia = [6, 0, 0]`, `psd = True`.
- `warp-drive` stacked-adapter Gram `Q_stack`: tight `N=4` (`inertia=[0, 8, 0]`), tight `N=8` (`inertia=[0, 16, 0]`), non-trivial `G_B!=G_A` (`inertia=[8, 0, 0]`), non-zero singular `G_B` (`inertia=[1, 1, 0]`).
- Farkas Wall-Breaker ray: `b^T y = -32/113`, `3^53 - 2^84 = 40432553845953101497907`, `mcproof` dual floor `= 13`.
- Krein `BRIDGE_12`: non-scalar `G_3 = diag(3,1,1)` splits `UL` `[2, 0, 1]` vs `LU` `[1, 0, 2]`.
- Anti-Goodhart sharp rational bound: `k_h = 66` PASS (`k_h = 65` FAIL); conservative `loom` bound `k_h = 70` PASS.
- `transverse-interp` `GL(2)` bilinear invariance (`det = 7/1`), `siliquant` `R_cross` exact, `G5-07` cross-polytope rank (`diag(3,2)`: `0 != 1`; `3I`: `1 != 2`; `n=3 diag(3,2,2)`: `1 == 1`), `HoloEmit` verified ISA `12` bitwise `UInt32` ops (`0` native add/carry/shuffle).

## Section 3.3 Parity Audit Summary (Law-4 Honesty)

| ID | Claim | Live Disk Verdict |
|---|---|---|
| `3.3.1` | Lean toolchain drift & axiom profiles | `CONFIRMED_NUANCED` |
| `3.3.2` | 0 sorry != 0 axioms in fractal-neural-synthesis | `CONFIRMED_BUG` |
| `3.3.3` | Ideal Lean semantics vs quantized/Triton/CUDA runtime | `CONFIRMED_GAP` |
| `3.3.4` | Hardware provenance mismatch on wc-showcase Track 1 | `FALSIFIED_FALSE_ALARM` |
| `3.3.5` | Weft invariant drift (<=85 vs <85, M7/M12) | `CONFIRMED_BUG` |
| `3.3.6` | SiliGemma model inventory drift | `PARTIAL_DISCLOSED_ERRATA` |
| `3.3.7` | Inkling arch pin claimed against silqing .slqi | `FALSIFIED_ON_SILQING` |
| `3.3.8` | Zone-B MAX_INT_BITS drift (2048 vs 3321 vs 3322) | `CONFIRMED_3WAY_DRIFT` |
| `3.3.9` | CFRP checker 3.38 ksi vs 2.40 ksi limit | `CONFIRMED_DISCLOSED` |
| `3.3.10` | Repeat-count statistics (2 vs 3 repeats & A/A floor) | `PARTIAL_NUANCED` |

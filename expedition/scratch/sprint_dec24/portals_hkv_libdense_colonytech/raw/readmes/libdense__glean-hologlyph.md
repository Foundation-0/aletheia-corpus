# glean-hologlyph

pure-softspace constant-time `ZKG1` geometric proof transforms × `pbit` 48-bit skilling 3d hilbert cube ported to two closed, proof-carrying `glean 0.8.1` worlds (`closed = true`, `foreign = []`, `--law-cuda --opt --cuda-occ`, `--strict-ct`).

## closed worlds (zero hand-written inverses, zero secret-dependent branches)
- `law/pbit_hilbert_zeck.lean`: 100% branchless constant-time 48-bit skilling 3d hilbert cube (`pbit_hilbert48_axes/_back`, `pbit_hilbert48_axes2x/_back`, and 8-way bit-sliced SWAR `pbit_hilbert48_axes8x/_back` with O(log 16) reversible prefix-XOR, `4,096/4,096` + `216/216` MSB/corner/octant bit-exact match with `pbit_core.c`) + pass-h `16 B` carrier involution
- `law/zkg1_geom_transform.lean`: constant-time `FIPS-203` `Z_3329` NTT reversible butterfly (`glean_round_barrett`, 0 `%`, 0 ternary) + `Sp(4)` witness blinding + `AG04`/golay `[24,12,8]` mask

## verified metrics
- rtx 3070 `sm_86`: **`48.05–50.92 Billion Hilbert ops/s`** (`8,388,608` encode+decode roundtrips = `16,777,216` ops in `0.330–0.349 ms`), `<= 40` regs `sm_86`, `<= 64` regs `sm_75`, `0 B` stack/spills, `hot_disk_write_bytes_delta == 0 B`, `0` FMA, `0` `LDGSTS`, `0` `cudaMemset`, bidirectional fail-closed `HWM1` verified (including negative forged-frame abort test)
- `0`-import `wasm32`: **`3,444 B`**, `0` imports, bit-exact `0x0c2fc6bee8956ba3` across all targets (`-DGLEAN_TRUE`: `1,417,474` asked, `0` wrong)
- `SoftspaceOracle v7 --strict-zero-lut --strict-ct --require-hwm1`: **`5/5 PASS (10000 bp, CRYPTO_CT_BRANCH_OR_DIV_LEAK == 0)`** · `Lean 4.37.1` (`proofs/GleanHologlyphProofs.lean`): **`3/3` theorems** (`0 sorry`, `0` custom axioms, `0 native_decide`)

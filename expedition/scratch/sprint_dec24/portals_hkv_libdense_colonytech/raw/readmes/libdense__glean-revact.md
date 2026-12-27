# glean-revact

pure-softspace wave e `RevAct-Sp(4)` + `N4/N2/N5` optimizer + `Super8` QKV core ported to three closed, proof-carrying `glean 0.8.1` worlds (`closed = true`, `foreign = []`, `--law-cuda --opt --cuda-occ`).

## closed worlds (zero hand-written inverses)
- `law/revact_sp4_layer.lean`: exact symplectic `RevAct-Sp(4)` forward + `*_back` `0 B` activation-tape reverse pass (`1,000`-layer exact rewind, discrete cotangent step, PTX `__funnelshift_l` native `rotl32`, and S15 4-lane × 8-bit carry-free SWAR `revact_sp4_swar4_step/_back`)
- `law/n4_n2_n5_optimizer.lean`: `N4` root + `N2` sparse scout overlay + `N5` involutory XOR WAL (`memcmp == 0`) + strung braid audit (`strung = 1`, `0` runtime checks) + `SC-049` projection step
- `law/super8_qkv_core.lean`: `64 B` `Super8` symplectic QKV manifold (`49,152×` cut vs `3 MiB` FP16 table) + `N3a` vacuum skip + native `rotl32` + pass-h `{1,1,1,1}` involution

## verified metrics
- rtx 3070 `sm_86`: **`420.646 Gevals/s`** (`531,103,744` real evals in `1.263 ms`, `<= 38` regs `sm_86`, `<= 39` regs `sm_75`, `0 B` stack/spills), `40,960/40,960` `1,000`-layer active rewinds (`BAR.SYNC.AND` `N3a` vacuum skip), `hot_disk_write_bytes_delta == 0 B`, `0` FMA, `0` `LDGSTS`, strictly fail-closed bidirectional `HWM1` verified (`hwm1_fail_closed_verified == 1`)
- analytical `--grad-check`: **`4.952e-12`** (`<< 1e-4`), `SC-049` crosstalk **`5.551e-17`** (`<< 1e-12`), `hwm1_tamper = 128/128`, `n5_wal_memcmp0 = 1`, `revact_1000L_zero_tape_exact = 1`, `revact_swar4_isolated_exact = 1`
- `0`-import `wasm32`: **`1,502 B`**, `0` imports, bit-exact `0xffafb7ee5904aff0` across all targets (`-DGLEAN_TRUE`: `0` asked, `0` wrong)
- `SoftspaceOracle v7`: **`5/5 PASS (10000 bp)`** · `Lean 4.37.1` (`proofs/GleanRevactProofs.lean`): **`4/4` theorems** (`0 sorry`, `0` custom axioms, `0 native_decide`)

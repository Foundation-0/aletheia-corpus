# glean-jolt

pure-softspace `jolt` and `pulsar` inner loops compiled as 5 closed, proof-carrying `glean 0.8.1` worlds (`closed = true`, `foreign = []`), with zero hand-written inverse functions, zero hot luts, zero fma, zero `libm`, and single-source `glean_hd` execution across c11, portable `sm_75`/`sm_86` cuda graphs, freestanding `0`-import `wasm32`, and `aarch64` neon.

## closed glean 0.8.1 worlds (18 laws, 36 proved forward/reverse entry points)

| world | file | state size | mechanized `_back` inverses (`glean.returns`) |
| --- | --- | --- | --- |
| `h3_n3a_trit_codec` | [law/h3_n3a_trit_codec.lean](law/h3_n3a_trit_codec.lean) | `<= 256 b` | zero-division 5-trit unpack (`243/243` + `13/13` invalid catch), `byte6` (`144/144`), 3-quint (`125/125`), theorem h3 `-0.0` canonical tag, 32-weight block/lane `trade` |
| `spec_tree_n5_kv` | [law/spec_tree_n5_kv.lean](law/spec_tree_n5_kv.lean) | `<= 1,024 b` | involutory `n5` speculative kv xor rollback (`memcmp == 0`), `b = 4` concurrent `n2` branch overlay undo, fused `mtp-3` 3-head rollback (`slot 0` `prefix_n4` immutable), `strung = 1` braid parity probe |
| `h32_e8v_lattice_codec` | [law/h32_e8v_lattice_codec.lean](law/h32_e8v_lattice_codec.lean) | `<= 256 b` | `h32-q3` 8x3-bit bit-planar unpack, `e8v-3.25b` 24-bit `d_8` even-parity unpack, `l1` `20 b` `o(changed)` additive 128-bit incremental seal patch & unwind |
| `pulsar_cymatic_fold` | [law/pulsar_cymatic_fold.lean](law/pulsar_cymatic_fold.lean) | `<= 256 b` | `24d = 8d + 8d + 8d` cymatic phase fold/unfold (`0 b` wave history, avoiding `d = 16` sedenion zero-divisors), zero-lut cyclic paley `0x05c5` golay `[24,12,8]` encode + syndrome (`2,324/2,324` 1..3-bit heal, `64/64` 4-bit detect) |
| `jolt_route_table_16k` | [law/jolt_route_table_16k.lean](law/jolt_route_table_16k.lean) | `15,392 b` | `15.1 kib` on-chip `40 x 384` expert/kv routing table `o(1)` xor seal transition & rewind + pass-h `{1,1,1,1}` vacuum involution |

## verified bare-silicon benchmarks & certification

- **rtx 3070 (`sm_86`) phase v cuda graphs (`18/18` kernels `0 b` stack/spills, `<= 40` regs `sm_86`, `<= 64` regs `sm_75`, `0` `cudaMemset`, `0` `ldgsts`, `0` fma, `0 b` hot disk):**
  - `512 kib` l2-resident `n5` speculative kv rollback: **`0.896 us`** (`err = 0`, `memcmp == 0`, `4` regs)
  - `1.0 mib` l2-resident zero-lut `n3a-3trit` (`2.125x`) decode sweep: **`76.20 gb/s`** (`33,554,432 / 33,554,432` verified, `32` regs)
  - 5-phase in-vram swarmchamber (`apex-100` zero-lut wafom qmc + `3x` nc + golay heal + `n2` repair + `67`-eval re-cert + da'at sign-off + merlin funnel early-exit): `63,488` clean + `1,024` repaired + `1,024` quarantined (`100%` nc catch) = `65,536` conserved (`4,459,520` evals, `5.94 gevals/s`, `20` regs)
  - split timing budget: `t_hot_gpu = 1.248 ms`, `t_hot_wall = 1.273 ms`, `t_cold_bin = 0.136 ms`, `hot_disk_write_bytes = 0 b`
- **formal verification (`lean 4.37.1`, `-DwarningAsError=true`, `0 sorry`, `0` custom axioms, `0 native_decide`, `0 mathlib`):**
  - `5/5` master theorems proved in [proofs/GleanJoltPulsarProofs.lean](proofs/GleanJoltPulsarProofs.lean): `spec_tree_n5_kv_exact_rewind`, `h3_n3a_5trit_byte_bijection`, `h32_l1_inc_seal_commutes_and_unwinds`, `pulsar_cymatic_fold_unfold_exact`, and `jolt_route_table_and_hutter_mdl_sound`.
- **drop-in legacy parity & security (`highwayman v1.0.0` + `l1` `20 b` seal):**
  - `0` mismatches across `kimi` `n3a-3trit`/`byte6`/`n3a-5lvl`, `dsv41` `h32-q3`, `qwen4` `e8v-3.25b`, `15.1 kib` `hwm1` state table, and `pulsar` golay `[24,12,8]` (`include/glean_jolt_compat.h`, `include/glean_pulsar_compat.h`).
  - `hwm_daat20_t` `160/160`, `hwm_oracle160_t` `64/64`, `hwm_sl2_t` (`88 b` step+rewind), `hwm_fabric_pkt_t` (`128 b`), `rs [16,12,5]` 4-erasure heal, `hwm_domain_merkle_root`, `hwm_ack_verify_exact`, and `l1` `20 b` `o(changed)` incremental seal (`128/128` tamper).
- **10-way cross-architecture bit-exact parity (`0x23ec3cc8fbc92e83`):**
  - identical across rtx 3070 `sm_86`, `sm_75` cubin, `gcc -O3`, `gcc -O0`, `clang-19 -O3`, `athanor v4` (`llvm-mca-19 -mcpu=znver3` `ipc 2.88`, `0` fma), `asan/ubsan`, `-DGLEAN_TRUE` (`64/0`), `x86_64` avx2 parity node (`11,248 kib` peak rss), `aarch64` neon parity node (`10,160 kib` peak rss `<= 12 mib`), and freestanding `0`-import `wasm32` (`12,290 b`).
- **`softspaceoracle v7` (`--strict-zero-lut --require-hwm1 --no-cold-alloc --check-cuda --check-wasm`):**
  - `8/8` files pass at `10000 bp` (`v = []`, `bn = []`).

## build & verify

```bash
make verify
make oracle
```

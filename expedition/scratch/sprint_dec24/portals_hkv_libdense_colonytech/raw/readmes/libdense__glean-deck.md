# glean-deck

pure-softspace `libsoftdeck` + `softwarp` ported to four closed, proof-carrying `glean 0.8.1` worlds (`closed = true`, `foreign = []`, `--law-cuda --opt --cuda-occ`), eliminating 100% of hand-written inverse bijections while compiling from a single `GLEAN_HD` law source across c11, portable `sm_75`/`sm_86` cuda graphs, `0`-import `wasm32`, and `aarch64` neon.

![glean-deck bare-silicon benchmarks](assets/glean_deck_benchmarks.svg)

## closed glean worlds (zero hand-written inverses)

| world | file | state | synthesized laws (`*_back` proved by `glean.returns`) |
| :--- | :--- | ---: | :--- |
| `deck64_feistel` | `law/deck64_feistel.lean` | `16 B` | `deck64_factored_6r`, `deck64_pow2_6r`, `deck64_factored_pair`, `deck64_pow2_pair`, `deck64_factored_1r` |
| `deck128_pair` | `law/deck128_pair.lean` | `16 B` | `deck128_at_6r`, `deck128_passh_vacuum`, `deck128_pair_step` |
| `deck_ml_n4_n2` | `law/deck_ml_n4_n2.lean` | `2,048 B` | `deck_ml_round_even`, `deck_ml_round_odd`, `deck_ml_6r_zoom`, `deck_ml_gray_step` |
| `softwarp_core` | `law/softwarp_core.lean` | `1,320 B` | `warp_quota_trade`, `warp_quota_trade_p64`, `warp_bucket_factored_6r`, `warp_bucket_pow2_6r`, `warp_n2_delta_apply`, `warp_n5_wal_commit`, `warp_n5_braid_read` (`strung = 1`) |

every inverse (`index_of`, multi-limb zoom inverse, `N3b` reverse gray-code step, `N5` transactional xor wal rewind, `N2` delta undo, and pass-h `{1,1,1,1}` vacuum involution) is generated automatically by `glean 0.8.1` (using kernel-proved native `mulhi64` lowering to `__umul64hi` on cuda, `__uint128_t` on 64-bit cpu, and exact 32-bit split on `wasm32`) and proved in the lean kernel.

## verified bare-silicon benchmarks (rtx 3070 `sm_86`, `0 B` stack/spills, `<= 40` regs)

| benchmark | `libsoftdeck v2` | `glean-deck` (`0.8.0`) | `glean-deck` (`0.8.1` `mulhi64`) | parity / status |
| :--- | ---: | ---: | ---: | :--- |
| `1B` weighted `softwarp_core` draws (`10^15`) | `1,109 ms` (`0.901 Gdraws/s`) | `164.491 ms` (`6.079 Gdraws/s`) | **`85.101 ms` (`11.751 Gdraws/s`)** | **`13.04x` vs v2 receipt**, `xor = 0x35f30ce79a56d2bf` |
| `10^8` exhaustive `deck128_pair` (`1.56 MiB` L2 tile) | `94.010 ms` (receipt) | `57.618 ms` | **`54.389–59.897 ms`** | `0` dups, `0` inv errs (`1.57x–1.73x`) |
| `1,000,003` prime `deck64_feistel` (cyclewalk) | `0.140 ms` (`7.14B/s`) | `0.124–0.152 ms` | **`0.142–0.154 ms`** (`6.48–7.03B/s`) | `0` dups, `0` inv errs |
| `0`-import freestanding `wasm32` | `23,694 B`, `0` imports | `12,562 B`, `0` imports | **`12,562 B`, `0` imports** | `47%` smaller, exact `0x6f13c6bc918e0630` |
| `100T`-token python `SoftWarpDataLoader` | `PeakRSS ratio 1.0005` | `PeakRSS ratio 1.0000` | **`PeakRSS ratio 1.0000`** (`16,256 KiB`) | `65,536/65,536` bit-exact v2 parity, `0` dups |
| `SoftspaceOracle v7` strict audit | `Oracle v5` `11/11` | `Oracle v7` `9/9` | **`Oracle v7` `11/11` (`10000 bp`)** | `v = 0`, `bn = 0`, `sm_86 <= 40` regs `0` spills, `sm_75 <= 63` regs `0` spills |
| formal proofs (`Lean 4.37.1` + `glean 0.8.1`) | `10` theorems | `10/10` + `4/4` worlds | **`10/10` + `4/4` worlds + `mulhi64_split_exact`** | `0 sorry`, `0` custom axioms, `0 native_decide`, `855,562 / 0` `-DGLEAN_TRUE` |
| `highwayman v1.0.0` + `L1` incremental seal | legacy `HWM1` `128/128` | `daat20 160/160`, `L1 128/128` | **`daat20 160/160`, `oracle160 64/64`, `L1 128/128`** | bidirectional GPU<->host verified, `RS [16,12,5]`, merkle, ack |

## pairing with `libsoftdeck`

- drop-in c11 compatibility bridge: `include/glean_deck_compat.h` (`0` api breakage, `0xf94934d3e74fd9f9` verified across live repos)
- drop-in python `SoftWarpDataLoader`: `python/glean_deck.py` (`65,536/65,536` bit-exact item & bucket parity against `libsoftdeck v2`)

## build & verify

```sh
make verify
make oracle
```

full certification artifacts: `DAAT_GLEAN_DECK_RECEIPT.md`, `PEER_REVIEW_IPR_LOG.md`, `MANIFEST_SHA256.json`, and `receipts/seal_*.json`.

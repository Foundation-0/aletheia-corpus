# glean-train

pure-softspace local ai training substrate compiled to closed, kernel-proved reversible `glean 0.8.1` (`draft-lmtlssss-glean-00`) worlds.

## overview

`glean-train` eliminates hand-written inverse, rollback, incremental sealing, nullspace projection, and dataloader duplication across colony local ai training toolchains (`pure-softspace-ai-training`, `NeonMath-PureSS-0.76M`, `softspace-local-ai/engines/qwen4_1t`, `sovereign-harness`, `softspace-story-foundry`, and `morpheus-local-foundry`) while keeping dense 40-layer fp16/bf16 tensor-core gemms (`cublasGemmEx` / `wmma::mma_sync`) at peak roofline flop/s.

all 7 training worlds are closed (`closed = true`, `cuda_occ = true`, `foreign = []`), compiled once from lean `4.35.0` via `glean --law-cuda --opt --cuda-occ` into single-source `GLEAN_HD` c11/cuda/wasm headers, and composed cleanly alongside `glean-deck` (`6.079 gdraws/s`, `peakrss ratio 1.0000` over `100t` tokens) using wave `gt0` per-slice `GLEAN_SAID_*` header guards.

## closed worlds

| wave | world | laws | highlights |
| :--- | :--- | ---: | :--- |
| `gt0` | `glean 0.8.1` + `glean-deck` | 4 worlds | per-slice `GLEAN_SAID_{BASE,FIXEDQ,IEEE,WHOLE64,TRADE,BARRETT}` guards + portable `GLEAN_CUDA_LAUNCH_BOUNDS` |
| `gt1` | `law/train_revact_sp4.lean` | 5 | `revact_sp4_step` / `_back` (`0 b` activation tape, `1,000`-layer exact rewind `memcmp == 0`), `super8` (`64 b`, `49,152x` cut), `n3a` vacuum skip, fused q32.32 analytical vjp (`--grad-check = 0.0 << 1e-6`), single-eval `wafom_pt` (`92.17–92.68 gevals/s` on rtx 3070) |
| `gt2` | `law/train_n5_armour.lean` | 5 | real `k = 4` speculative `n5` lookahead pareto + shared-root ties soup, real 64-step in-ram xor wal ring + `o(log 64) = 6` `nc-poison` loss-spike bisection (step `37` quarantined, `100%` baseline loss restored), `eqsat-ipr` + `u58` sidon ribbon, `strung = 1` (`0` runtime checks) |
| `gt2` | `law/train_n4_adamw.lean` | 2 | full reversible `n4 full-h32` q16.48 adamw (`w_n4`, `m_n4`, `v_n4`, pure-integer newton-raphson `rsqrt`, decoupled weight decay) + true ieee-754 binary16 fp16 `apex-100` stochastic rounding (`1,000`-step fp16 ulp cliff eliminated: `0x3bea` vs naive frozen `0x3c00`) |
| `gt2` | `law/train_sc049_proj.lean` | 1 | q16.48 two-pass gram-schmidt nullspace projection tiled to arbitrary dimension (`d = 64, 256, 2048`: `<= 1.61e-13 << 1e-12` across `16` anchor slots, bit-exact `_back`) |
| `gt2` | `law/train_l1_iseal.lean` | 2 | `l1` `o(changed)` additive 128-bit incremental seal (`128/128` 1-bit tamper catch, exact `_back`) |
| `gt3` | `law/qwen4_prefix_tree.lean` | 3 | `q4prefixtree16k` shared `n4` prompt kv prefix + `b = 4` `n5` xor rollback + 40-layer `n3a` curvature gating + `strung = 1` |
| `gt4` | `law/train_tree_rlvr.lean` | 4 | counterfactual `b = 4` tree rlvr + `rg-ipr` prefix-xor mid-history splice + `s17` register brent `p = 1..6` + hutter `2x` mdl (`64/64` dummy rejected) |

## quick verification

```bash
make verify
make verify-all   # adds athanor v4 (SF4_RULES_IN tamper refusal), glean-opt zero-tcb lean certs, and 10-way homelab parity
```

## certification summary

- **formal proofs:** 7 closed `glean 0.8.1` worlds (`22` laws, `closed = true`, `foreign = []`, `draft-lmtlssss-glean-00` section 12 conformant) + `proofs/GleanTrainProofs.lean` (`lean 4.37.1 -DwarningAsError=true`, `7/7` theorems, `0 sorry`, allowed axioms only) + `glean-opt` `6/6` zero-tcb lean `4.35.0` certificates.
- **oracle v7:** `10000 bp` (`v = []`, `bn = []`) across all c11, shared-library abi, `0`-import `wasm32` (`23,560 b`), python cold bindings & verifier (`6/6`), and cuda `sm_86`/`sm_75` (`1/1`: `<= 40` regs `sm_86` `100%` occ, `<= 62` regs `sm_75`, `0 b` gpu stack/spills, `0` fma, `0` ldgsts, `0` `cudaMemset`).
- **highwayman v1.0.0:** bidirectional gpu↔host (`inbound_tamper_refused = 1`, `d2h_hwm1_ok = 1`), `daat20` `160/160`, `oracle160` `64/64`, `l1` `128/128`, `rs[16,12,5]` 4-erasure healing, `hwm_domain_merkle_root`, `hwm_ack_verify_exact`, and `hwm_decide_bus` (`0` inner pcie transfers, `0 b` pcie logits).
- **athanor v4 (`llvm-19`):** `SF4_RULES_IN=bin/sf4_tampered_rules.hwm1` fail-closed refusal (`athanor_tamper_refused = 1`), `0` fma instructions, bit-exact parity across `gcc -O3`, `clang-19 -O3`, and `athanor v4`.
- **parity & throughput:** `92.17–92.68 gevals/s` (`102.88m` 5-phase evals in `1.110–1.116 ms` on rtx 3070 `sm_86`, `0 b` hot disk) and identical `0x3bbf0243d23cd200` (7 worlds + `glean-deck`) + `0x006300b589f893ee` (5-phase swarm) across `rtx 3070 sm_86`, `sm_75`, `gcc -O3/-O0`, `clang-19 -O3`, `asan/ubsan`, `glean_true`, `athanor v4`, `0`-import `wasm32`, `python/verify_glean_train.py`, `nuc1` (`x86_64`, `11.11 mib`), and `orangepi5plus` (`aarch64`, `10.12 mib <= 12 mib` peakrss).

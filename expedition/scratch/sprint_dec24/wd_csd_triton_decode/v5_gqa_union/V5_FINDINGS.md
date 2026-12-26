# `WD-CSD v5` CPU-Certified Engine (`v5_gqa_union/`) — Findings & Seals

**Scope:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU execution, `0` Lean builds, `H4=0`, `PRIV=0`, `0` bare asserts). Ready for Round-1 blinded pre-GPU audit and guarded live RTX 3080 (`sm_86`) benchmark (`bench_wd_csd_v5_gpu.py --run-live-gpu`).

## 1. All Four `v4` Bottlenecks Eliminated (Verified Offline on `sm_86` PTX/Cubin + CPU)
1. **Zero Hot-Path Python Tax + CUDA Graph Capture/Replay:** `bind_decode()` validates keyed BLAKE2b MAC + full pairwise workspace/readonly byte-range disjointness ONCE at bind time; `BoundDecodeV5._fast_version_check()` runs in **`1.205 us/call`** (`90x` faster than `v4`'s `108.39 us/call`), and `capture_cuda_graph()` captures all 4 Triton kernels (`0` host syncs, `0` scalar reads, `0` dynamic allocs).
2. **Vectorized `LDG.E.128` Split-Half `INT4-V` (`0` `ld.global.b8`):** `V` is packed as `[B?, Hkv, N, D//2]` `uint8` (low nibble `[0..D/2-1]`, high nibble `[D/2..D-1]`) with implicit unit inner strides and enforced 16-byte outer alignment. Across ALL **`46/46`** compiled `sm_86` specializations (`Triton 3.9.0`, `ptxas -v -arch=sm_86`): **`0` register spills**, **`0` scalar `ld.global.b8`**, **`0` `__assertfail`/`trap`**, **`0` `wmma`/`tf32`/`bf16`-arith**, **`<= 96` regs** on ALL `20/20` `gather_union_v5` variants (`88-96` regs, `3x ld.global.v4.b32` on `D=128 MODE=1/2/3`), `<= 64` regs on `compact_union_v5`, `<= 40` regs on `reduce_v5`, and `<= 117` regs (`4` warps, `2.0` waves) on all `14/14` `screen_split_v5` variants (incl. `(MASKED=False, AUDIT=True)` & BOTH `MEAN_ANCHOR=False/True`).
3. **GQA `G x 1` Union-Tile + `v3` Adaptive Split-K (`CHUNK_C=16, MAX_SPLITS=64`):** `compact_union_v5` builds ONE `(UnionIds, UnionBits, UnionCount)` worklist per KV head (`G in {1..8}`) with exact `G`-bit per-head activity masks (`0` extra clusters pruned, bit-exact per-head output), gathered via `BC_SUB=16` micro-tiles and pure IEEE-754 `tl.dot(..., input_precision="ieee")`.
4. **Dual Certified Anchor Modes (Exact-Q Proved, `0` Violations):**
   - **Mode A (`mean_anchor=False`):** drop-in `lo_min = (mid - width) - pad`.
   - **Mode B (`mean_anchor=True`):** certified cluster-centroid lower bound `lo_anc = max(lo_min, (mid - ((1/255)*abs_dot + 2^-126*q_l1*scale)) - pad)` on fully live clusters (`((c+1)*BC <= len) | (len == N)`), falling back strictly to `lo_min` on partially masked clusters. Strictly dominates Mode A (`204/256` random exact-Q clusters strictly tighter) with `0` violations across cancellation (`CE6`), BF16 round-up (`CE7`), subnormal/FTZ (`CE8a`), and `length=1 < BC` partial-mask (`CE8b`).

## 2. Exact Verification Receipts (`3x R4`: `-I -B`, `-I -O -B`, `-I -B -W error`)
| Artifact | Gate / Scope | `3x R4` Bit-Exact SHA-256 | Payload / Verdict |
|---|---|---|---|
| `verify_v5_exact_bound.py` | Pure-Python exact-Q (`5/5` suites, `8/8` CE, `256` 3-term + `256` `lo_mean` + `BC_SUB=16` binary32 sims, `16/16` faults) | `b601ff0b0ff8` | `ad71ca1c1c0f`, **`0` viol**, **`16/16` faults** |
| `test_wd_csd_v5_cpu.py` | Phase A (`46/46` `sm_86` cubins) + Phase B (`TRITON_INTERPRET=1`: `24` CE1-CE8 runs, `8` `N=257` mixed-len, `G=1,3,4,8`, `BC=32,64`, tamper/alias/AST/bench fuzzer) | `29dd83027789` | `4ca43afc7642`, **`0` viol**, **`0` spills**, **`0` `b8`** |
| `bench_wd_csd_v5_gpu.py --dry-run` | Flash-only GQA, `nvml_v2` `<50 MiB`, `100 Hz` `>=95 Hz/95%`, Mode A + B eager + CUDA Graph bit-parity, `mkstemp` post-exit publish | `710ce96d363f` | **PASS** (Dory L5 snapshot found) |
| `wd_csd_v5_triton.py` | Production engine (`BoundDecodeV5`, `CapturedDecodeGraphV5`, MAC seals, `cert_scope`, `s_tile = c_tile*(BC//16)`) | AST `0` asserts/`item`/`device_assert` | **`1.205 us`** O(1) guard |

## 3. Target RTX 3080 (`sm_86`) Roofline Gates (Unchanged from `v5` Spec)
- `synthetic_passkey 128K` (`G=4`): Mode A `<= 430 us` (`3.5-3.9x` vs Flash); Mode B `lo_mean` `<= 230 us` (`6.5-8.8x` vs Flash); `Dory-2.0-4B L5 8K` (`G=3`): `< 80 us` (`1.55-1.82x` vs Flash); **`0` certificate violations** across all arms.

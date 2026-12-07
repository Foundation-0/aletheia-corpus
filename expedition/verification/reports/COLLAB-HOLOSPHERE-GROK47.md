# COLLAB-HOLOSPHERE-GROK47: Ampere `sm_86` Bare-Metal Kernel, Numerics, Coalescing & Next-Level Fusion Audit (V2)

- **Council ID:** `COLLAB-HOLOSPHERE-OPTIMAL` (`#3062`, `#3070`, `#3126` — Reviewer 1)
- **Date (UTC):** `2026-11-25`
- **Audited Live V2 Target (`track-s114-silisphere-fused-kernel-transformer/` + `notes/`):**
  - `su2_holonomy_scan_sm86.cu` (`2,074` lines, SHA-256 `15f9b3a2cd55752edc24e33664f8c6a3d60a8ade24036345ef7ebdc9def1f79f`)
  - `s114_fused_ops.py` (`1,453` lines live / `64,778 B` SHA-256 `ee1620b3088660022ee97d5cd36a2008aed9294afadc52f2d76bfd13a7a862b6`)
  - `su2_holonomy_triton.py` (`471` lines, SHA-256 `750fee713663dd8284514b08090c06f884e1a849798145abeedbdbc3d1bc5e46`)
  - `ptxas_sm86_zero_spill_receipt.json` (`27/27` kernels, SHA-256 `749f9b4b959a1dd2a27d05931ed8e051df898b406e89e1a504c8206b59cd9c23`)
  - `s114_v2_zero_permute_cayley_bench.py` (`SHA-256 = 48c6eaad06549444580fbdee1077284abacec87e9f89314e532966219f306d71`)
  - `PREREG_S114_SILISPHERE_FUSED_ENTITY.md` (`5fa927a0...`), `HOLOSPHERE_SILICON_GEOMETRY_MANIFESTO.md` (`c3897624...`)
- **Provenance:** `grok 1.0.92 -m grok-4.7-build-fast --reasoning-effort low --no-subagents --max-turns 14 --always-approve --no-memory --disallowed-tools search_replace`, strictly read-only (`0` repo writes, all target SHA-256s identical pre/post), CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`), `SOP-11` zero-model-pollution prompt.

---

## Critical Pre-GPU Bugs & Numerical Hazards

Static review only (no `nvcc`, no GPU). V2 scan indexing, tail lanes, and the Cayley `su(2)` Jacobian are structurally sound. The serious defects are the spherical-SLERP backward cliff right above `m2 = eps^2`, `q_norm` of a zero quaternion, and parity/stride/occupancy mismatches.

### P0 — SLERP antipode: `m_active` does not stop an `O(eps^-3)` spike

`fused_spherical_slerp_hopf_bwd_sm86` and `fused_spherical_slerp_hopf_bwd_bf16_sm86` (`su2_holonomy_scan_sm86.cu:772-774` and `:1379-1381`).

Forward always evaluates `inv_m = rsqrt(m2 + eps*eps)` (`:690`, `:1296`). Output `m * inv_m` stays finite and collapses toward 0 as `mixed -> 0`.

Backward sets:

```text
m_active = m2 > eps*eps
inv_m    = m_active ? rsqrt(m2 + eps*eps) : 0
inv_m3   = inv_m^3
gm       = go * inv_m - dot(go, m) * inv_m3 * m
```

(`:791-794`, `:1397-1400`).

`h_u ~ -R_phi(d_u)` with `cos(alpha) ~ sin(alpha)` is exactly `mixed -> 0`. Just below `m2 = eps^2`, `gm` is hard-zero. Just above it, `inv_m3 ~ (2 eps^2)^(-1.5)`. With the holonomy default `eps = 1e-6` that is about `3e17`; with `fused_spherical_step` default `eps = 1e-4` (`s114_fused_ops.py:1346`) it is still about `1e12`. `h_active` / `d_active` (`:745-746`, `:1353-1354`) only drop the radial terms `ch` and `cd`. They do not clamp `inv_m3`, and they do not cover this cancellation.

`atomicAdd` of that `gm` into `grad_alpha_logit` (`:839-842`, `:1448-1451`) can overflow fp32.

**Patch:** delete the `m_active` zeroing. Always use `inv = rsqrt(m2 + eps*eps)`. If `m2 < eta` (about `1e-3`, not `eps^2`), stop the radial piece: `gm = go * inv` and do not form `inv_m3`. Same change in the reference branch (`s114_fused_ops.py:882-883`).

### P1 — `q_norm(0)` is the zero quaternion, and it sticks

`q_norm` (`su2_holonomy_scan_sm86.cu:142-146`) does `rsqrt(max(n2, eps*eps))` and multiplies the components. A zero input stays zero; it is not renormalized to `(1,0,0,0)`. The V2 inclusive product (`:1031-1035`) is `q_mul(prev, q)` then `q_norm`. One underflowed fiber becomes the zero section for every later `t`. `su2_cayley_from_raw` (`:200-209`) does not call `q_norm` and is unit by algebra. `su2_exp_from_raw` (`:191-197`) floors `theta` with `eps` and then calls `q_norm`, so a true zero `w` is safe, but a zero scan state is not.

**Patch:** if `n2 <= eps*eps`, return `q_identity()`.

### P1 — `atomicAdd` on `grad_alpha_logit` is a cross-row race

Every row's lanes add into the same `[D]` buffer (`:719`, `:839-842`, BF16 `:1448-1451`). The sum is mathematically right; the fp32 atomic order is scheduling-dependent, so bitwise backward is not deterministic. BF16 does not change that: the atomic is still fp32.

**Patch:** write a per-row partial `[n_rows, D]` (or a CTA register reduction) and do one deterministic reduction. Do not use device atomics inside the row loop.

### P1 — Triton V1 tanh is not the CUDA map

`su2_holonomy_triton.py:93-95` and `:324-326` use `exp(2*clamp(r, -10, 10))`. `:359-361` zeros `dw` when `|r| > 10`. CUDA uses `tanhf` and `sech^2` with no clamp (`su2_holonomy_scan_sm86.cu:188-189`, `:1230-1233`). Triton also renorms the scan combine with `1e-12`, not `eps` (`su2_holonomy_triton.py:45`). Triton is exp-only; V2 Cayley never goes through it (`s114_fused_ops.py:380-386`).

**Patch:** call `libdevice.tanh` / `sech^2` and the same `eps` as `q_norm`, or refuse `backend="triton"` unless `|omega|` is inside the clamp.

### P1 — stride contract is real, but `// 4` and `// 3` are silent

`su2_holonomy_transport` requires finite `eps > 0` (`s114_fused_ops.py:1239`) and `D` split into quads (`:1245`, reshape at `:1267`). V2 accepts contiguous `[B,H,T,D]` or a single `transpose(1,2)` and otherwise copies (`:464-470`, `:473-480`). Quad strides are `stride(i)//4` and omega strides `stride(i)//3` (`:524-529`). A view whose element stride is not a multiple of 4 or 3 is not rejected; the kernel walks the truncated quotient.

`sqk` is applied after transport (`:1426-1429`): per-block scalar `c` commutes with left `SU(2)` action, and `_safe_unit_norm` after `U` matches `U` after norm because `U` preserves the Euclidean norm. Equivariance holds. The norm uses a hard-coded `eps=1e-4`, not the holonomy `eps`, and it is a separate kernel.

### P2 — Cayley `2x2` adjoint matches its own forward; `A16` checks but still emits

`cayley2x2_quad_fwd` (`:246-262`) is the block map `[[c,s],[-s,c]]` on `(x0,x1)` and `(x2,x3)`. `c^2+s^2 = 1`, so the backward `gx` (`:282-287`) is the transpose, and `gw = 2d * (g0*y1 - g1*y0)` (`:288-291`) is the skew generator of that same matrix. `holosphere_hopf_s3_cayley2x2_fwd_sm86` (`:1518-1523`) applies Hopf residual `g*(u*h)` first, then Cayley. Backward (`:1553-1577`) differentiates that order: Cayley adjoint, then `conj(u)*g_prod` into `grad_h`, radial `sech^2` into `d.x`. `D % 4 == 0` is required because both kernels are one thread per quad (`:1469-1472`).

`siliquant_a16_dequant_hopf_sm86` (`:916-955`) syndrome-counts with five `__popc` masks, then still expands all 16 bits into four `float4`s. A nonzero syndrome does not suppress the store. The `[16,11]` name and the 16-sign payload disagree.

`sincosf_nospill` (`:168-183`) quadrant signs for `q & 3` match `sin/cos` of `q*pi/2+r`. V2 Cayley correctly skips it (`:1017-1018`, `:1185-1195`). The rational backward `dw_i = 2d * (g_i - 2d * (g_w + g.w) * w_i)` with `d = 1/(1+||w||^2)` matches `d/dw` of `(1-||w||^2, 2w)/(1+||w||^2)`. `tanh` chain rule `angle_scale*(1-tanh^2)` is applied (`:1230-1233`).

V2 tail: invalid `t` writes identity (`:1013-1023`) on the high lanes; right-multiplication by `I` leaves the prefix in lane 31, which is the next tile's `carry` (`:1036`). `!f_ok` fibers are not stored (`:1040`). `__syncthreads` at `:1024`, `:1038`, `:1055` sit outside thread predicates, so partial `n_blocks` does not deadlock. Backward suffix is `shfl_down` plus a future `carry_s` (`:1147-1163`), tiles run last to first (`:1110`). `g_du = conj(u_{t-1}) * (s * u_t)` (`:1167-1172`) matches left prefix `U_t = U_{t-1} * du_t`.

## Memory Coalescing, Occupancy & `sm_86` Silicon Critique

Ampere L2 sector is 32 B. GA104M is 48 SMs, up to 102 KB shared memory per SM, 256-bit GDDR6X. `BHTD_F_GRP = 4`, `BHTD_T_TILE = 32`, block 128, `__launch_bounds__(128, 4)` (`su2_holonomy_scan_sm86.cu:35-37`, `:969`).

Thread map: `f_local = tid & 3`, `t_local = tid >> 2`, scan warp `wid = tid >> 5` owns fiber `wid` and lane = time (`:996-1000`, `:1026-1037`). One warp therefore covers 8 times x 4 fibers, not 32 consecutive times.

**Q/K/V `float4` at `D = 64` (`n_blocks = 16`) or `D = 128` (`n_blocks = 32`), contiguous `[B,H,T,D]`.**
Four consecutive lanes at one `t` touch 4x16 B = 64 B, 64 B-aligned when `f_base` is a multiple of 4. That is two full 32 B sectors (100% of the sectors touched). A warp is eight such segments, 512 B useful, 16 sectors. It is not one 512 B burst. Each segment sits in a 128 B L1 line whose other 64 B is the next group of four fibers (`f_base+4` is +64 B). One CTA uses half of each line; the partner CTA owns the other half. `D = 128` does not widen the segment: `BHTD_F_GRP` is still 4, so the warp still issues 64 B every `stride_t` (256 B at `D = 64`, 512 B at `D = 128`).

**V1 `[B,H,n_blocks,T,4]` after permute.**
32 consecutive times are 32x16 B = 512 B = four 128 B lines = 16 sectors, also 100% sector fill, half as many segments. The permute that builds that layout reads and writes Q, K, V, and `omega`. In fp32 that is about `2 * (3 + 0.75) = 7.5` times one `[B,H,T,D]` tensor. V2 spends the same useful Q bytes with about 2x the load segments and zero permute bytes. Sector waste is not the V2 Q problem; segment count and L1-line sharing are.

**`omega` `float3`.**
Four fibers are 48 B, not 64 B. `f_base = 4` or `12` starts 16 B into a sector, so 48 B spans three sectors (`48/96 = 50%`). `f_base = 0` or `8` is about `48/64 = 75%`. V1's `[F,T,3]` layout is a 12 B stride along `T`, which is worse. SoA `float4` planes would make omega `LDG.E.128`.

**Shared memory.**
`sh_mx[4][40]` is conflict-free: banks of `8*f+t` for `f<4`, `t<8` are 32 distinct banks. `sh_q[4][34]` scan access `sh_q[wid][lane]` is 32 consecutive `float4`s. Threads `i` and `i+8` hit the same four banks, so the scan transpose is **4-way bank-conflicted**. The comment at `:965` ("100% bank-conflict-free") is wrong for `sh_q`. Pad the `float4` row to a stride of 32+odd bank offset, or store four scalar arrays like `sh_m`.

**Receipt vs launch.**
`ptxas_sm86_zero_spill_receipt.json`: 27/27 kernels, 0 B stack and 0 B spill. V2 forward shared memory is 2176 B (`sh_q[4][34]`), backward 1920 B (`3 * sh_m[4][40]`). Those match the source. Register file reaches up to **61** on `bhtd_bwd` f32 Cayley:

| Kernel | Regs | smem |
| --- | --- | --- |
| `bhtd_fwd` f32 exp | 38 | 2176 |
| `bhtd_fwd` f32/bf16 Cayley and bf16 exp | 40 | 2176 |
| `bhtd_bwd` f32 exp | 53 | 1920 |
| `bhtd_bwd` bf16 exp | 48 | 1920 |
| `bhtd_bwd` bf16 Cayley | 56 | 1920 |
| `bhtd_bwd` f32 Cayley | **61** | 1920 |
| SLERP f32 fwd/bwd | 48 / 56 | 0 |
| SLERP bf16 fwd/bwd | 40 / 56 | 0 |
| Cayley2x2 fwd | 22-25 | 0 |
| Hopf+Cayley2x2 bwd | 46 | 0 |

65,536 registers per SM. `__launch_bounds__(128, 4)` only forces four resident blocks (512 threads, 33% of 1536). It does not cap occupancy.
- Forward at 40 regs: `65536/5120 = 12` blocks exactly, 1536 threads, 100% occupancy. Shared memory `12*2176 ~ 26 KB`.
- Backward f32 Cayley at 61 regs: `65536/(61*128) = 8` blocks, 1024 threads, 32/48 warps, **67%**.
- SLERP backward at 56 regs and 128 threads, bounds `(128, 4)`: same 8-block / 67% ceiling. Four full HBM passes (`:734-842`) with no shared-memory tile. A row refits in L1 only while `3 * n_quads * 16` stays in the configured L1; `D = 8192` is about 96 KB of inputs and falls through to L2/HBM three or four times.

Stall sources on the scan: three `__syncthreads` per 32-step tile (`T = 2048 -> 192` barriers), 4-way `sh_q` conflicts, and `shfl` plus `MUFU.RCP` on the 61-reg backward. Aggregate SASS in the receipt (3324 `FFMA`, 179 `MUFU.RCP`, 81 `MUFU.RSQ`, 103 `LDG.E.128`) is whole-TU, not per kernel.

## Concrete Next-Level Fusion & Optimization Blueprint

Target: one producer-consumer launch family so QKV holonomy + `sqk` + optional Cayley stays cleanly inside `<= 1.10x` of fused RoPE-2D-nGPT. A global permute to `[B,H,n_blocks,T,4]` is the wrong fix (~7.5 Q-tensors of extra traffic). Keep `[B,H,T,D]` and coalesce in the CTA.

1. **`su2_holonomy_scan_sm86.cu` — widen the coalesced fiber group to 128 B.** Set the load group to 8 fibers (8x16 B = one L1 line per `t`) or, when `n_blocks >= 32`, one warp with `lane = fiber` at a fixed `t` (32x16 B = 512 B, 16 full sectors, one segment). Transpose that tile in shared memory, then run the existing 5-step `shfl_up` scan along `t`. Keep `BHTD_F_GRP = 4` only for the tail CTA. Store `omega` as three `float4` planes (or a padded `float4`) so the prologue is `LDG.E.128` at 100% sectors instead of 50-75%.
2. **Kill the `sh_q` 4-way bank conflict.** Split `sh_q` into four scalar `[4][33]` arrays (stride 33, same trick as `sh_m`'s 40) or pad each `float4` row so consecutive lanes do not share banks. The backward `sh_m` layout is already the right pattern.
3. **`q_norm` and SLERP patches above, in both CUDA and `s114_fused_ops.py`.** Those are correctness, and they also cut the `MUFU.RSQ`/`RCP` spike that shows up as 61 registers on the Cayley backward (the f32 Cayley backward is the occupancy limiter).
4. **Fuse the launch boundaries.**
   - `w_omega` (`s114_fused_ops.py:1405-1417`) should write the scan tile or fuse with QKV, not materialize `[B,H,T,nb,3]`.
   - Fold `sqk` into the `q_mul` store (`:1045-1052`): one `fmaf` per component, drop the extra norm kernel unless `ngpt` is on, and use the same `eps` as the scan.
   - `su2_untransport_*` (`:582`, `:1723`) is `conj(U)*y` and belongs in the attention epilogue, not a later 256-thread kernel.
   - `holosphere_cayley2x2_*` is already one quad per thread and 22 registers: inline it on the MLP store that produces `x`, instead of a second launch over the same `n_quads`.
   - SLERP: one shared-memory pass over a 32-quad chunk. Compute `h2`, `d2`, `m2`, and `dot(go,m)` from the tile, store `grad_h` / `grad_delta`, and reduce `grad_alpha` in registers. That removes three HBM streams and the atomic.
5. **`su2_holonomy_triton.py` — align or restrict.** Either align tanh, `eps`, and the suffix (`tl.cumsum` at `:291-293` must stay a true future-sum, matching `shfl_down` at `su2_holonomy_scan_sm86.cu:1147-1163`) or keep Triton as an exp-only debug backend and send `map_mode="cayley"` and BF16 only to the CUDA V2 entry points.
6. **Occupancy knob.** After SLERP and `q_norm` cleanup, re-check the f32 Cayley backward; if still above 48 registers, evaluate `__launch_bounds__(128, 8)` cleanly for `sm_86`.

**Highest ROI order:** SLERP `inv_m3` smooth clamp (`m2 < eta ~ 1e-3`), `q_norm(0) -> q_identity()`, `stride % 4`/`% 3` check, fix `sh_q` 4-way bank conflict, widen to 8/32-fiber CTA load + SoA `omega`, then fuse `sqk` / `Cayley2x2` / `untransport`.

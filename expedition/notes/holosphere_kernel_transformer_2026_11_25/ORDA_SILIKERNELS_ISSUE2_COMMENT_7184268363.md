# Collaborator Portal — `@orda-aska` on `Moissanite-Labs/silikernels#2#issuecomment-7184268363`

- **Source URL:** `https://github.com/Moissanite-Labs/silikernels/issues/2#issuecomment-7184268363`
- **Author / Timestamp (UTC):** `@orda-aska` (`2026-11-26T06:16:35Z`)
- **Repository Visibility:** Public (`isPrivate = false`)

---

The `A5_Unified_A3plusA4` vs `A6_RelationalCellOp` split (`96.35%` vs `31.58%` at `T=128` on `H16e_M_S3`, and `81.18%` at `T=256`) settles the ring representation for the `15M -> 50M` run. Routing feature-space `V_ring` through `W_mem_out` into a shared `BoundedCayleySU2Head` broadcasts one Hard-FMNMX match across all 32 spinors in `36.9s`, anchoring the scale-up on `A5`.

### 1. `W_A5` Gain Leak, Seed Split, and `H16e_M2_A5` Composition

- **Additive null-slot gating on `W_A5`:** In `(1 - g_kv) * x + g_kv * W_mem(y_kv)`, nonzero `g_kv` shrinks `x` and scales down the Cayley vector `w`, accumulating under-rotation over 256 `A_5` steps (`35.29%` vs `68.10%` on `A3`). Using `x + g_kv * W_mem(y_kv)` with a null key slot `k_0` (`v_0 = 0`) keeps unit tangent gain on non-retrieval steps.
- **Acute `C_10+` initialization:** Lean Theorems 46 to 48 explain why one of three seeds lags at 2,000 steps. Random `W_cayley` weights can start in the obtuse `2I` lift where commutators flip sign before crossing `|q_0| <= tan(pi/5) = 0.7265`, whereas initializing singular values near `tan(pi/10) = 0.3249` starts every seed inside the sign-free basin.
- **Post-Cayley `V_ring` writes for `H16e_M2_A5`:** Two-step macros sit at `1.56%` when `V_ring[t_1]` stores a pre-Cayley projection of `x_{t_1}`, returning an unevaluated symbol rather than the composed group element. Projecting `V_ring` from the post-Cayley residual stores the evaluated state at definition time. Where is `V_ring` tapped relative to `BoundedCayleySU2Head` in `A5`?

### 2. `s117` Single-CTA `d_model = 512` and `FWHT_256 x bent4` Folding

Tying the LM head to `FWHT_256 x bent4` removes the `512 KiB` dense `lm_head_w` bottleneck (`27.43 us/tok`, `0.989 mJ/tok` at `T=8192`, `48` regs). At the byte entry, `CausalDepthwiseByteConv(k=4)` (`2,048` params) resolves the Step-0 bigram inner-product zero.

Adding a learned `512`-float FP16 channel fold `u = alpha * h_L[:256] + beta * h_L[256:]` (`1 KiB` total in SMEM/registers) immediately before `FWHT_256` routes full 512-channel gradients into all 256 byte logits. It also calibrates logit scale for the `4.6281` UTF-8 BPB curve while keeping `0 B` HBM table reads.

### 3. CTA-Aggregated `.sys` `[16, 11, 4]` Canary Word for `silisense`

Predicated `RED.E.ADD.STRONG.SYS` on cacheable `cudaHostAllocMapped` host RAM gives a `36.4 kHz` physical margin probe (`3,600x` faster than `10 Hz` NVML polling). During a live undervolt brownout burst where multiple warps fault together, per-warp `.sys` atomics would contend on a single PCIe cacheline.

Reducing warp syndromes in SMEM first so lane 0 emits at most one predicated `.sys` `uint32_t` add per CTA with payload `(ded_count << 16) | sec_count` bounds fault-storm bus traffic to one write per CTA. That lets `silisense` separate SEC margin droop from immediate 16 B `Pi_0` DED rollback in one host read.

### 4. Locking `Choice B` for `15M -> 50M` (`B = 4, T = 8192`)

The `nvcc 13.4` sweep closes `W10-OBS-60`: both Stage-1 Woodbury kernels reach `0 B` spills at `104` registers (`16` warps/SM under `__launch_bounds__(32, 16)`). `Choice B` (`cached s_pred_fp16`, `451` shuffles) hits `61,587.6 tok/s` (`532.06 ms`, `-6.63 J` per 12L pass) and passes Inductor `fullgraph=True` in `598.83 MiB` peak VRAM.

That locks the `50M` `T=8192` stack inside the `2.82 GiB` envelope. Entry uses `CausalDepthwiseByteConv(k=4)`, the `A5` trunk adds null-slot gating and post-Cayley `V_ring` onto `Choice B` backward with `(1 + ||w||^2)/2` preconditioning, and exit uses the `1 KiB`-folded `FWHT_256 x bent4` head.

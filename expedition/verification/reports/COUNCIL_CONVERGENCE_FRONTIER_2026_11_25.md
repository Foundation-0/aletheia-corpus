# Frontier Convergence Discovery Council Synthesis (`2026-11-25` / `#3265`)

- **Council Scope & `SOP-11` Compliance:** Four independent non-Gemini external frontier architectures executed read-only (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `0` repo edits, `0` GPU runs), strictly under **`SOP-11`** (ZERO mention of model names, vendors, tiers, or CLI harnesses inside any delegated prompt). Provenance recorded strictly below and in `verification/AUDIT_LOG.md`.
- **Participating External Verifiers & Run Provenance:**
  1. **Inquiry 1 (`sm_86` `< 20 us/tok`, `cp.async` Woodbury Backward, & `30 kHz` BER Physics):** `grok 1.0.92 -m grok-4.7-build-fast --reasoning-effort low --no-subagents --disallowed-tools search_replace` (Part (a) `89` L in session `01a21592-2276-7d52-aec4-27a5e86ecb85` before `180s` stream cutoff; Parts (b)+(c) `69` L `RC=0`). *(Failover note: upstream `grok-4.7 --reasoning-effort high` `[540s]` and `opencode-go/grok-4.7` `[420s]` timed out inside reasoning/streaming before emitting body text.)*
  2. **Inquiry 2 (Barrington $A_5 \subset SO(3)$, Relational Holonomy $\Delta U_{L_k}$, & `H16e-v4`):** `opencode v2.4.1 run --auto --archived -m opencode-go/gpt-6-luna` (`120` L, `RC=0`).
  3. **Inquiry 3 (`HoloSphere-V3` Native `T=8192` `15M->50M` Numerical / QAT / `AdamW` Kill-Gates):** `qwen 0.28.4 -m qwen4-max --approval-mode plan --advisor off` (session `607fe233-db6b-4a9a-962e-e87e3ded8abf`: `76,255 B` reasoning pre-`340s` `RC=55` + clean resumed output `117` L, `RC=0`).
  4. **Inquiry 4 (Law-5 Cross-Spine Exact-Operator Synthesis Across Spines I–V):** `vibe 3.1.4 --model mistral-large-4-0 --thinking medium --max-turns 1` (`215` L, `RC=0`), plus standalone pure-$\mathbb{Z}/\mathbb{Q}$ `-I -B` oracle confirmation in Python.

---

## Executive Top Breakthroughs & Pre-GPU Go/No-Go Directives

1. **`< 20 us/tok` Ampere `sm_86` Blueprint (`d=512` & `d=256`, `0 B` Spills):**
   - On `GA104M` (`1,245 MHz`, `20.00 us` = `24,900` cycles, `25.72 us` `d=512` v2 CellOp = `2,668` cycles/layer -> needs `-593` cycles/layer; `33.69 us` `d=256` = `3,495` cycles/layer -> needs `-1,420` cycles/layer): **`32x (VOTE.BALLOT + 5x POPC)` per row** costs `~480-800` cycles/layer (`19-30%` of the layer!). Collapsing SECDED to **one ballot + 5x `POPC` per 32-row tile** (`~360` cycles total across `12` layers = `0.29 us`), keeping `16` independent `IDP.4A` partials in registers (`+16` regs on top of `48`, well under RF cap) with **one** `5`-hop `SHFL` (`105` cycles), moving weights from per-row `LDS.128` (`~20-30` cyc) into RF, and holding `MUFU.RSQ` (`~14` cyc XU stall) strictly off the MMA/INT dependency chain reaches **`~22.6 us` CellOp / `~23.8 us` E2E (`d=512`)** (breaking `< 20 us` once `SHFL`/row `LDS` collapses), and adopting `spec8`'s `4` independent `IMMA.16832` K-slices drops `d=256` to `~14.6-18.2 us/tok` (`< 20 us`).
   - **`Chunk32` Woodbury Backward Past `100k tok/s`:** Choice B's `1.2543x` win (`61.6k tok/s`) came from cutting static `SHFL` (`616 -> 451`), NOT memory (`~75%` of time tracks dependent `SHFL` reductions). Choice B's `6,336 B/warp` (`101,376 B <= 102,400 B` at `16` warps/SM) leaves no room for a per-CTA `cp.async` double buffer; only `4`-warp Choice A (`67,584 B + 4,096 B swizzled s0_stage[2][32][32]`) fits at `16` warps/SM. Clearing `> 100k tok/s` (`<= 327.6 ms / 12L`) requires halving static `SHFL` (`451 -> ~220`) via **tiled `32x32` FP16 `HMMA`/`WMMA` (`16x8x16`) panels + warp-transpose register blocking** rather than `cp.async` alone.
2. **Silicon `30 kHz` `.sys` BER Canary vs `Vmin` Droop (`0/48` Bits `1..3` Hole & Epoch-Rotated Close):**
   - `Vmin` droop (`L*di/dt` on simultaneous Tensor-Core/INT columns) violates long carry chains -> **flips MSBs / nibble bits `1..3` without flipping LSB bit `0`**, bypassing LSB-only SECDED while combinational faults disappear on the next cycle. `MEMBAR.ALL.SYS` stalls all SM system traffic unless predicated on fault (`@P0`).
   - **Cure:** Keep governor GPU-side per `N=256`-token epoch (`α = 1/32` Q16 EWMA; step down at `SEC >= 2` or `e >= 2/256`; hold in `(0, 2/256)`; step up only after `16` clean epochs = `4,096` tokens; DED immediately drops 1 bin & locks until `64` clean epochs = `16,384` tokens; min dwell `4` epochs) + **epoch-rotated bit plane (`b = epoch & 3`) + `bit1^bit2^bit3` parity** closing all `4` nibble planes at zero PCIe cost!
3. **`HoloSphere-V3` Native `T=8192` (`15M -> 50M`) — 5 Critical Numerical Traps & Mandatory Fixes (`F1–F8`, `G0–G7`):**
   - **Trap 1 (`~92–94%` Dead Woodbury Readouts at Step 0):** Per-head `R^32` can hold at most a `256/32 = 8` tight frame (`Welch coherence >= 0.1657`; `32,896 = C(256,2)+256` includes self-pairs), NOT `256` mutually orthogonal vectors per head; orthogonal butterfly preserves `<e_k, v_t> = 0` for `b != b'` -> only repeated bytes (`sum p_b^2 ~ 0.06–0.08`) produce backward gradient! **Mandatory `F1`:** `C=4`/`C=8` causal depthwise byte conv pre-injection (`~2–3k` params) OR `8` raw-orthogonal + `8` context-mixed heads (~`100x` faster feature formation).
   - **Trap 2 (`gamma > 0.999` vs `FP16`/`BF16` `S_ckpt` & `pow_gamma`):** `BF16` has `8x` worse mantissa (`u_BF16/u_16 = 8`); for `gamma = 0.99999`, `FP16` ckpt drift hits `1.11e-2` -> **mandatory `F3` `FP32 S_ckpt`** (`+128–192 MiB`, `B=4` at `50M d=768 L=16 T=8192` totals `~5.2 GiB <= 6.5 GiB`) + **`FP32` `pow_gamma`** (`gamma < 0.5848` flushes `gamma^31` to `0` in FP16; a 5-bit exponent LUT gives `+41.4%/-29.3%` error).
   - **Trap 3 (`[16,11,4]` Parity in QAT Inner Loop = `-3.2 dB SQNR`):** Covering radius `2` adds `E[wt] = 1.4375/16` -> `2.08x` variance (`-3.2 dB` SQNR + EF chatter); move parity enforcement to post-hoc / MSB-only (`F4`), normalize **`H_4/2` (`F2`, avoiding iter-8/16 `65536` FP16 Inf)**, and leak EF at `beta_ef = 0.99 + hysteresis 0.1s` (`tau_Adam = 10 < T_chatter > 20`).
   - **Trap 4 (`CayleySU2` `32.5x/128x` Lock-In & NR Radial Leak):** `||w||=8` compresses step by `32.5x` (`1.1e5` steps stall) and detached NR polish leaks `27%` radial gradient over `T=8192` in FP16 (`ε~3e-3`). **Mandatory `F5`:** `||w|| <= 8` clamp + Cayley metric preconditioner `(1+||w||^2)/2` + per-step tangent projection `gU -= <gU, U> U` (`~12` FLOPs/quat).
   - **Trap 5 (`int8 S_prefix` Absorbing-Zero Recency Bias):** Entries `|s| < s_q/2` trap at `0` (`~1.1%/step`), systematically biasing `N=8` argmax toward recent context when `Delta < 0.089 M_r` -> use `FP16` shadow tile (`+16 KiB/seq/layer`, `F6`).
4. **Barrington $NC^1$ Gaps, $\Delta U_{L_k}$ Rel-Holonomy Nesting, & `H16e-v4`:**
   - Missing pieces for universal $NC^1$: input-conditioned `IF(bit, g0, g1)` group selection, exact `2I` subgroup retention (continuous `q(w)` leaves `2I`, single chart omits `-1`), quotient $\pm I$ sign loss for phase-sensitive nesting, call-stack / boundary preservation (nested calls overwrite parent `tau_0`), and soft backward surrogates (`y_fwd = V_{argmax}`, `y_bwd = sum p_j V_j` projected onto $T_\Delta S^3$) for discrete `V_ring` credit.
   - Proposed **`H16e-v4` Benchmark:** Depth `1..6` DAG expressions over `A_5` (`a=(12345)`, `b=(123)`, `[a,b]=(142) != e`) with `IF(i,g0,g1)`, `CALL(L_j)`, `INV`, `COMM(L_i,L_j)`, `SEQ(L_i,L_j)`, `>= 2` nested `COMM` levels, balanced 60-way + binary `e`/`!=e` + Barrington Boolean-formula subset, trained at `T <= 32` and evaluated OOD on unseen call trees at `T_eval in {64, 128, 256}`.
5. **Law-5 Cross-Spine Exact-Operator Unification (`N2`-Candidate + Live `-I -B` Verified):**
   - **`bent4` = Heisenberg/Clifford / `gr U_n(F_2)` Symplectic Polar Form; `A_16` = `Z^{16}` Carry-Cover (`BRIDGE_03`):** `q(x) = x_1x_3 + x_2x_4 in F_2` has polar `B(x,y) = x_1y_3 + x_3y_1 + x_2y_4 + x_4y_2 (mod 2)` = Heisenberg central commutator = degree-2 bracket of `gr U_n(F_2)` (`M3` shears). Sign lift `(-1)^{q(x)}` factors cleanly through `pi: Z^{16} -> F_2^{16}` (`ker pi = 2 Z^{16}`), whereas integer Hadamard/WHT sums depend on `ker pi` carries (`BRIDGE_03`).
   - **Unified Non-Abelian Krein-Holonomy Detector `K_t`:** `K_t = diag(G - (rho(U_t)L_t)^T G (rho(U_t)L_t), 3 - |tr Delta U_t|^2)`. By Schur's Lemma on irreducible `rho(A_5) subset SO(3)`, scalar `G=I_3` erases holonomy order; ANY non-scalar SPD `G in GL_3(Q)` splits `[L_t, rho(U_t)] != 0`. **Verified live (`python3 -I -B`, exact `Fraction`):** for `U=(0 1 2)` and `L=diag(3/5, 6/5, 3/5)`, `G=I_3` gives `(1, 1)` blindly while `G=diag(3,1,1)` yields **`n_-(G - (UL)^T G (UL)) = 1` vs `n_-(G - (LU)^T G (LU)) = 2`**, alongside **`16/16` SEC** and **`120/120` DED** separation on exact `[16,11,4]` carry-cover integers!

---

## Section 1 — Inquiry 1: Ampere `sm_86` (`< 20 us/tok`), `cp.async` Woodbury Backward & `.sys` BER Physics

### 1.1 Latency Budget & SASS Stall Stack (`1,245 MHz`, `1,245` cyc/us)

| Kernel (`12` Layers, Batch `1`) | Measured Time | Total Cycles | Cycles / Layer | Status vs Target |
|---|---:|---:|---:|---|
| `d=256` `uniform_cell_8warp` (`IMMA`, `75` reg) | `33.69 us` | `41,944` | `3,495` | `-1,420` cyc/L needed for `< 20 us` |
| `d=512` v1 scalar FMA + `512 KiB` FP32 LM | `252.34 us` | `314,163` | `26,180` | Eliminated by `IDP.4A` + `FWHT_256` |
| `d=512` v2 `16x IDP.4A` + `FWHT` LM (CellOp) | `25.72 us` | `32,021` | `2,668` | **`< 35 us` beat; `-593` cyc/L for `< 20 us`** |
| `d=512` v2 full E2E (prologue+CellOp+LM) | `26.97 us` | `33,578` | `2,798` | Remaining LM/epilogue = `1.25 us` (`4.6%`) |
| `spec8` fused `4x IMMA.16832` | `8.31 us` (`1.039/br`) | `10,346` (`1,294/br`) | `1,294` | Floor for 4-independent `IMMA` = `~12.5-14.6 us` |

**Concrete SASS/PTX Mechanisms to Hit `< 20 us/tok` (`0 B` Spills):**
1. **Collapse `32x (VOTE.BALLOT + 5x POPC)` per row -> `1x` per 32-row tile:** Per-row ballot + 5 `POPC` (`~15-25` serial cycles x `32` = `480-800` cyc/layer = `19-30%` of the 2,668-cycle v2 layer) shrinks to `~30` cyc/layer (`0.29 us` total over 12L) via one parity-plane ballot computed by lane 0.
2. **Accumulate `16x IDP.4A` in RF across K-chunks, then ONE `5`-hop `SHFL` (`105` cyc) per vector** rather than per-row `SHFL` serialization (`32 x 5 x 21 = 3,360` cyc would exceed total runtime if serialized).
3. **Hold reused weight row & Cayley scalars in RF (`48 -> 64-80` regs stays `0 B` spill & single-CTA occupied)** to avoid `LDS.128` (`~20-30` cyc when missing bank broadcast).
4. **Keep `MUFU.RSQ` (`~8` issue cyc / `~14` latency cyc quarter-rate XU) strictly off the MMA/INT scoreboard chain**; dual-issue Cayley `FFMA` (`norm_sq` / tangent step) under `IMMA`/`IDP.4A` latency (`d=256` reaches `~14.6-18.2 us` by adopting `spec8`'s `4` independent `IMMA.16832` K-slices).
5. **Single `BAR.SYNC` per layer** (`12 x ~40` cyc = `0.39 us`) using warp shuffles inside rows -> projected `d=512` lands around `~22.6 us` CellOp (`~23.8 us` E2E) cleanly below `35 us` and clears `20 us` once RF pinning replaces per-row `LDS`.

### 1.2 `cp.async` Double-Buffering Layout & Path Past `100k tok/s` (`Chunk32` Backward)

- **Why `cp.async` alone does NOT break `100k tok/s`:** Both Choice A (`67,584 B`) and Choice B (`101,376 B <= 102,400 B`) are **1-warp-CTA kernels at `128` regs (`16` CTAs/SM = `65,536` RF limit, `104`-reg zero-spill knee; `__half2 gS_col[16]` still spills `272 B` at `--maxrregcount=80`)**. Removing `165` static `SHFL`s (`616 -> 451`) gave `1.2543x` (`532.06 ms`), proving **`~75%` of backward wall time sits on dependent `SHFL` chains**, not global `S0_head` latency.
- **Exact Swizzled `cp.async` Layout (16 B-Aligned, Bank-Conflict-Free):** Existing `32x33` FP16 tiles have `66 B` row stride (`!% 16`), so keep them as-is and stage `S0_head` (`2,048 B`) separately in **`s0_stage[2][32][32]` FP16 (`64 B` row stride, `128 B`-aligned base = `4,096 B`)** storing column `c` at `word = (c >> 1) ^ (row & 15)` (eliminates 2-way column conflicts across `32` banks x `4 B`), transferring `128 x 16 B` copies via `cp.async.ca.shared.global` with `commit_group; wait_group 1`.
- **SMEM Fit Table (`102,400 B/SM`):** `16 x 1-warp Choice A + 4,096` = `133,120 B` (**overflows** -> `12` warps); `16 x 1-warp Choice B` = `101,376 B` (`1,024 B` left -> stage doesn't fit); **`4 x 4-warp Choice A` (shared `4,096 B` stage)** = `83,968 B <= 102,400 B` (keeps `16` warps).
- **Unlocking `> 100k tok/s` (`<= 327.6 ms / 12L`, `1.624x` over Choice B):** Cut static `SHFL`s in half (`451 -> ~220`) by **paneling the `k` scan at size 32 and computing `32x32` FP16 outer/inner products via `HMMA`/`WMMA` (`16x8x16`) + warp-transpose register blocking**, retaining the scalar `k` recurrence only at panel boundaries.

### 1.3 Physical `Vmin` Droop Failure Modes & Quantitative Hysteresis Governor

- **Long-Path Skew (`0/48` Bits `1..3` Hole):** Tensor-Core / INT `L*di/dt` droop stalls high-bit adder carry chains -> **flips MSBs / nibble bits `1..3` while bit `0` remains clean (`(synd & 1) == 0`)**. Unlike SRAM/RF retention upsets, combinational pipe errors vanish next cycle once `Vmin` recovers.
- **System-Scope `.sys` Drain:** `MEMBAR.ALL.SYS` stalls every outstanding system transaction on that SM; `@P0` predication ensures `0` overhead on clean tokens, while `STRONG.SYS` targets host-mapped pages cleanly without stale L1/L2 lines (`10 Hz` NVML ZOH = `100 ms` blinds bursts `< 100 ms`).
- **GPU-Side Token-Epoch Hysteresis State Machine (`N = 256` tokens/epoch, `α = 1/32` Q16 EWMA `e`):**
  - **Step Down (`-1` clock bin / `+Vmin`):** `SEC_i >= 2` in one 256-tok epoch OR `e >= 2/256` (`0.0078125`).
  - **Hold Deadband:** `0 < e < 2/256` (min dwell **`4` epochs = `1,024` tokens** preventing PLL hunting).
  - **Step Up:** `e == 0` for **`16` consecutive epochs (`4,096` tokens, `~66.5 ms`)** AND DED latch clear.
  - **DED Immediate Latch:** First `DED` skips locator, steps down immediately, freezes up-steps, and clears ONLY after voltage/clock settle + **`64` clean epochs (`16,384` tokens)** with `SEC = DED = 0` (reset on any fault).
  - **Close Upper-Bit Hole Zero-Cost:** Rotate checked nibble plane `b = epoch & 3` across 4 epochs AND fold `bit1 ^ bit2 ^ bit3` parity into a spare `[16,11,4]` codeword bit.

---

## Section 2 — Inquiry 2: Barrington $NC^1$, Relational Holonomy $\Delta U_{L_k}$, & `H16e-v4`

1. **Seven Exact Gaps Between `CellOp` and Universal $NC^1$ Width-5 Branching Programs:**
   - **(1) No conditional `IF(bit, g0, g1)` group-selection primitive** (`q(w_t)` evolution is not formally bound to arbitrary bit-indexed branching-program instructions).
   - **(2) No discrete `2I` subgroup projection/maintenance** (single-step Cayley `q = (1+iw_1+...)/sqrt(1+||w||^2)` continuously leaves finite `2I subset SU(2)` and omits `-I` in one chart).
   - **(3) Sign-invariant `SO(3)` readout erases $\pm I$ lift distinctions**, obstructing later phase-sensitive lifts that require separating `u` vs `-u` in `2I`.
   - **(4) Missing explicit program counter & control/data-flow semantics** associating `FMNMX` routing with instruction bit selection and product ordering.
   - **(5) `K=8` slots lack stack/continuation push-pop semantics** (bounds simultaneously retained discrete slots unless compressed into real vectors; cannot support unbounded nesting).
   - **(6) Missing collision-free allocation / eviction-recomputation rules** tying subroutine arguments, return values, and boundary frames.
   - **(7) Linear `S_fast` accumulation (`gamma^t S_0 + eta sum gamma^{t-i} e_i x_tilde_i^T`) cannot substitute for ordered noncommutative group multiplication.**
2. **Relational Macro Holonomy ($\Delta U_{L_k} = U_{\tau_1} U_{\tau_0}^{-1}$, replay $U \leftarrow \Delta U_{L_k} U$) Failure Modes & Cures:**
   - **Exact Scope:** Works iff macro endpoint map satisfies left-action invariance $F(U) = g U$. Breaks immediately under right-action ($U \mapsto U h \implies U_1 U_0^{-1} = U_0 h U_0^{-1}$, colliding $hV \neq Vh$ unless explicitly conjugated $U_a h U_a^{-1}$) OR **nested invocations** where an inner macro overwrites parent boundary $\tau_0$ unless caller continuations preserve boundaries cleanly.
   - **Sign Aliasing:** Independent $\pm 1$ lifts shift $\Delta U \mapsto \epsilon_1 \epsilon_0 \Delta U$ (harmless for purely `SO(3)` readouts, conflicting under phase-sensitive interference).
   - **Hard `V_ring` Addressing Credit:** Keep discrete forward $y_{\mathrm{fwd}} = V_{\arg\max_j a_j}$ and use a parameterized softmax surrogate $y_{\mathrm{bwd}} = \sum_j p_j V_j$ ($p_j = \operatorname{softmax}(a/\tau)_j$, temperature floor `> 0`) for BOTH reads and writes, projecting quaternion gradients onto $T_\Delta S^3$ (`0` extra params).
3. **Sharpened Next-Order Benchmark (`H16e-v4`):**
   - Over $A_5$ generated by $a = (1\,2\,3\,4\,5)$, $b = (1\,2\,3)$ ($[a,b] = (1\,4\,2) \neq e$), acyclic DAGs with depth `1..6`, `8` named macros `L_0..L_7`, `>= 2` nested `COMM(L_i, L_j)` levels, plus `IF(i, g0, g1)`, `CALL(L_j)`, `INV`, `SEQ(L_i, L_j)`, balanced across all `60` $A_5$ classes (`chance = 1.67%`) AND a `50%` balanced Barrington Boolean-formula subset, trained strictly at $T_{\rm train} \le 32$ and evaluated OOD on unseen call trees & expanded words at $T_{\rm eval} \in \{64, 128, 256\}$.

---

## Section 3 — Inquiry 3: `HoloSphere-V3` (`T=8192`, `15M -> 50M`) Instabilities & Pre-GPU Kill-Gates

### 3.1 Pre-GPU Pass/Fail Kill-Gate Table (`G0–G7`)

| ID | Check Target | Hard Pass Threshold | Blocking Mitigation |
|---|---|---|---|
| **G0** | `H_4` orthonormal scaling (step 0) | `H4 @ H4^T / 4 == I`; quant/FP ratio `in [0.98, 1.02]`; iter amax `in [0.5, 2.0]` | Ratio `2.0`/`4.0` indicates unnormalized `H_4^2=4I` bug -> **block GPU run** (`F2`) |
| **G1** | `T=8192` gradient vs FP64 (`t in {1,31,32,33,4095,4096,8191,8192}`, `gamma in {0.5,0.9,0.99,0.9999}`) | FP32: rel-L2 `<= 1e-4`, cos `>= 0.999999`; Mixed FP16: rel-L2 `<= 1e-2`, cos `>= 0.9995`; SU2 comp cos `>= 0.9999` | Boundary spike `|g(32k+1)-g(32k)| > 1e-3` -> ckpt leak; SU2 cos drop -> adjoint order bug |
| **G2** | `FP16` `S_ckpt` rel-Frobenius drift & `pow_gamma` | Chunk `<= 1e-3` (`gamma<=0.99`), `<= 3e-3` (`0.999`); full 256 chunks `<= 1e-2`; **`gamma > 0.999 => FP32 S_ckpt`** | Drift above -> **FP32 `S_ckpt`** (NOT `BF16`, 8x worse mantissa); **`FP32` `pow_gamma`** (`gamma < 0.5848` flushes FP16) |
| **G3** | `step-0` QAT `A_16` STE / EF health | Dead frac (`500` steps & `|r|<s/4`) `< 20%` `@1k`, `< 5%` `@5k`; flips `5–40% -> 1–10%` `@2k`; `||r||_inf <= 2s`; parity conflict `< 5%` | Windup (`>15%` `@5k`) -> `beta_ef=0.99 + h=0.1s` or SR; parity conflict -> post-hoc ECC (`F4`) |
| **G4** | `CayleySU2` geometry & NR consistency | Max `||w|| <= 8` (`warn 4`), mean `<= 2`; NR input `||U||^2 in [0.5, 2.0]`; post-NR diff `<= 1e-6` (`FP32`); `||g_rad||/||g|| <= 1e-3` | `||w|| <= 8` clamp + `(1+||w||^2)/2` preconditioner + per-step tangent projection `gU -= <gU,U> U` (`F5`) |
| **G5** | `int8` `S_prefix` shadow desync | `P(argmax_shadow != argmax_FP32) <= 1%`; else margin fallback `Delta < 0.089 * M_r => FP32` | `FP16` shadow tile (`+16 KiB/seq/layer`, `F6`) |
| **G6** | Byte n-gram warm-up (orthogonality breaking) | Linear bigram probe from mixer `>= 2x` chance `@1k` steps; matrix eff rank `>= 64` `@2k`; mixer SNR `>= 3` | Failure confirms orthogonal dead-readout lockup -> bake **`C=4/8` byte conv / hybrid heads (`F1`)** |
| **G7** | Partial sum & `gamma` stability | `int32` IMMA partials `<= 2^31 - 1` via per-chunk rescale (unrescaled overflows at `t~4160`); sigmoid-`gamma`; `eta < 1+gamma` | Enforce chunk rescale & sigmoid-`gamma` (`F7`) |

### 3.2 Mandatory Architecture/Optimizer Fixes (`F1–F8`, `50M d=768 L=16 T=8192` VRAM = `~5.2 GiB <= 6.5 GiB` at `B=4` with `FP32 S_ckpt`)
- **`F1` (Mandatory anti-93%-dead-readout cure):** Depthwise causal byte conv `C=4`/`C=8` pre-injection (`~2-3k` params) OR hybrid `8` raw-orthogonal + `8` context heads (~`100x` speedup breaking equidistant `<h_i, h_j>=0` / Welch `0.1657` per-head frame lock).
- **`F2–F7`:** `H_4/2` orthonormal scaling; `FP32 S_ckpt` + `FP32 pow_gamma` + Choice A for `gamma < 0.98`; `beta_ef = 0.99 + h=0.1s` (master decay ONLY, parity decoupled from inner STE avoiding `-3.2 dB SQNR`); `||w|| <= 8` clamp + `(1+||w||^2)/2` Cayley preconditioner + per-step `12`-FLOP tangent projection avoiding `27%` FP16 NR radial leak; `FP16` shadow tile stopping `1.1%/step` absorbing-zero recency bias; sigmoid-`gamma` bounding `g_theta <= 1/e = 0.368` vs `3,014` spike.

---

## Section 4 — Inquiry 4: Law-5 Cross-Spine Exact Operator & Verified Exact-$\mathbb{Q}$ Witness

1. **`M3` `gr U_n(F_2)` <-> `bent4` Symplectic Identity & `BRIDGE_03` Carry Cover:**
   - With `x = (lane & 1, (lane>>1)&1, (lane>>2)&1, (lane>>3)&1) in F_2^4`, `q(x) = x_1x_3 + x_2x_4 in F_2` satisfies `bent4(lane) = (-1)^{q(x)}`. Its polar form `B(x,y) = q(x+y)+q(x)+q(y) = x_1y_3 + x_3y_1 + x_2y_4 + x_4y_2 (mod 2)` is **simultaneously** the Heisenberg/Clifford Pauli central commutator `[(x,0),(y,0)] = (0, B(x,y))` AND the degree-2 bracket of `gr U_n(F_2)` (`M3` `x_j = I + E_{j,j+1}`, `Prop H.1`).
   - Exact `BRIDGE_03` boundary: signed Clifford phases `(-1)^{q(x)}` factor through `pi: Z^{16} -> F_2^{16}` (`q(x+2y) == q(x) mod 2`), while integer Hadamard/WHT sums see `ker pi = 2Z^{16}`. `[16,11,4]` `s = Hd`, `pi = 1^T r mod 2` has XOR CNOT depth in `[3, 4]`.
2. **Unified Non-Abelian Krein-Holonomy Detector `K_t`:**
   - `K_t = diag(G - (rho(U_t)L_t)^T G (rho(U_t)L_t), 3 - |tr Delta U_t|^2)` with `rho: SU(2) -> SO(3) subset GL_3(Q(sqrt(5)))` and **non-scalar** SPD `G in GL_3(Q)`: Schur's Lemma proves scalar `G = I_3` erases holonomy order identically, whereas non-scalar `G` distinguishes non-commuting `[L_t, rho(U_t)] != 0` directly via exact inertia `n_-(K_t)`.
3. **Standalone Pure-$\mathbb{Z}/\mathbb{Q}$ Oracle Verification (Live Executed via `/usr/bin/python3 -I -B`):**
   - **SECDED Carry-Cover Theorem (`N2`-Candidate):** Over `[16,11,4]` (`H` columns `j=0..15` with overall parity `pi`), exhaustive `Z`-arithmetic check confirmed **`16/16` distinct weight-1 `(s != 0, pi = 1)`** syndromes AND **`120/120` weight-2 pairs `(s != 0, pi = 0)`** cleanly separated (`0` naive mod-2 SEC false positives).
   - **Non-Scalar Krein-Holonomy Order Asymmetry:** For 3-cycle `U = [[0,1,0],[0,0,1],[1,0,0]] in A_5 subset SO(3)` and `L = diag(3/5, 6/5, 3/5)` over exact `Fraction` Descartes charpoly inertia:
     - **`G = I_3` (scalar baseline):** `n_-(I_3 - (UL)^T(UL)) == 1` vs `n_-(I_3 - (LU)^T(LU)) == 1` (**blind: `(1, 1)`**).
     - **`G_3 = diag(3, 1, 1)` (Schur-broken non-scalar):** `n_-(G_3 - (UL)^T G_3 (UL)) == 1` vs `n_-(G_3 - (LU)^T G_3 (LU)) == 2` (**strict order split: `(1, 2)`**).

# Preregistration `PREREG-ORDA-V3-UPGRADES` — `@orda-aska` `silikernels#2#issuecomment-7184268363` `HoloSphere-V3` / `50M` Architectural Upgrades (`EXP-Q27a`..`EXP-Q27d`, `Portal 137`)

- **Protocol ID:** `PREREG-ORDA-V3-UPGRADES`
- **Locked Date (UTC):** `2026-11-26`
- **Source Collaborator Insight:** `Moissanite-Labs/silikernels#2#issuecomment-7184268363` (`@orda-aska`, `2026-11-26T06:16:35Z`, archived verbatim in `notes/holosphere_kernel_transformer_2026_11_25/ORDA_SILIKERNELS_ISSUE2_COMMENT_7184268363.md`).
- **Governance:** `SOP-12` (Zero-HARKing Automatic Steelmanned Preregistration), `CS-08` (`<= 0.5%` Non-Embedding Parameter Parity), `CS-25` (Zero-Drop Value Capture), `Law 3` (`R5` Causality & Tamper-Refusal Oracles), `Law 4` (Literal Grading), `Law 5` (Explicit Non-Commutativity Obstructions `W11-OBS-14..17` / `OBS-ORDA-29..32`).

---

## 1. Hypothesis `H19a` (`EXP-Q27a`) — `W_A5` Additive Null-Slot Gating (`x + g_kv * W_mem(y_kv)` + Learned Null Key `k_0`, `v_0 = 0`)

### 1.1 Exact Mechanism & Obstruction (`W11-OBS-14` / `OBS-ORDA-29`)
In `holosphere_v3_ablation.py:1245` and `A5_Unified_A3plusA4`, convex gating $x' = (1 - g_{\mathrm{kv}}) x + g_{\mathrm{kv}} W_{\mathrm{mem}}(y_{\mathrm{kv}})$ attenuates the carrier state $x$ on every step with $g_{\mathrm{kv}} > 0$, shrinking downstream Cayley tangent vectors $w = W_{\mathrm{cayley}} x'$ and compounding `256`-step non-Abelian $A_5$ under-rotation (`35.29%` vs. `68.10%` on `A3`). Replace convex damping with **additive residual injection + learned null key slot `k_0` (`v_0 = 0`)**:
$$y_{\mathrm{kv}} = \sum_{j=1}^{M} \alpha_j v_j + \alpha_0 \cdot \mathbf{0}, \qquad x' = x + g_{\mathrm{kv}}\, W_{\mathrm{mem}}(y_{\mathrm{kv}}),$$
preserving exact unit tangent gain (`1.0 * x`) on all non-retrieval steps when attention parks on `k_0`.

### 1.2 Controls & Preregistered Kill Gate (`CS-08`)
- **Controls:** Matched parameter count (`CS-08 <= 0.5%`, `+d_k` null key vector only) against `A5_Baseline` (`(1 - g_kv)*x + g_kv*W_mem(y_kv)`) across `3` seeds `{42, 137, 2026}` at `2,000` steps.
- **Kill Gate:** `CONFIRMED` iff `A5_Orda_NullSlot` lifts `256`-step $A_5$ OOD accuracy from `35.29%` baseline to **`>= 68.0%`** (matching/exceeding `A3`'s `68.10%`, $p_{\mathrm{Holm}} < 0.05$ or `3/3` seeds beating `A5_Baseline`) without degrading `H16e_M_S3` (`>= 94%` at `T128`); otherwise `PARTIAL` or `FALSIFIED`.

---

## 2. Hypothesis `H19b` (`EXP-Q27b`) — Acute $\mathcal{C}_{10}^+$ Basin Initialization ($\sigma_{\max}(W_{\mathrm{cayley}}) \approx \tan(\pi/10) = 0.3249$)

### 2.1 Exact Mechanism & Obstruction (`W11-OBS-15` / `OBS-ORDA-30`)
By `Track S119` Lean `#46–#48`, sign-free order-10 $2I = SL(2,5)$ commutators $[g_\alpha\tau_0 g_\alpha^\dagger, g_\beta\tau_0 g_\beta^\dagger] = +\tau_0$ live strictly inside the acute Cayley basin $\|w\| \le \tan(\pi/5) \approx 0.7265425$ ($|q_0| \ge \cos(\pi/5) = \phi/2$). Unscaled random `W_cayley` initialization allows `1/3` seeds to initialize in the obtuse `2I` sheet $\|w\| > \tan(\pi/5)$ where commutators flip sign before crossing the boundary. Rescaling initial `W_cayley` singular values to $\sigma_{\max}(W_{\mathrm{cayley}}) \approx \tan(\pi/10) \approx 0.3249197$ places `100%` of step-0 unit-norm inputs strictly inside $\|w\| < \tan(\pi/5)$.

### 2.2 Controls & Preregistered Kill Gate (`CS-08`)
- **Controls:** Exact `0`-param, `0`-FLOP initialization-only comparison against standard `A5_Baseline` initialization across `3` seeds `{42, 137, 2026}`.
- **Kill Gate:** `CONFIRMED` iff (1) CPU pre-check verifies `100.0%` of initial tokens/heads satisfy $\|w\| < \tan(\pi/5) = 0.7265$, AND (2) **`3 / 3` seeds converge (`>= 90.0%` accuracy)** on $A_5$ `T128` / `H16e_M_A5` `T64` within `2,000` steps (eliminating the `1/3` obtuse seed lag); otherwise `FALSIFIED`.

---

## 3. Hypothesis `H19c` (`EXP-Q27c`) — Strictly Causal Post-Cayley `V_ring` Write for `H16e_M2_A5` 2-Step Macro Composition

### 3.1 Exact Mechanism & Obstruction (`W11-OBS-16` / `OBS-ORDA-31`)
Confirmed directly in `holosphere_v3_ablation.py:1209–1267` and `A5_Unified`: `V_ring` is currently tapped **pre-Cayley** from $x_t$ before `BoundedCayleySU2Head` evaluates the path-ordered $SU(2)$ group product. On 2-step macro composition (`H16e_M2_A5`: `DEF L_k = g_{k,1} g_{k,2}; ... CALL L_k`), pre-Cayley `V_ring[t_1]` stores an unevaluated symbol rather than the composed group element, pinning `H16e_M2_A5` at chance (`1.56%`). Tapping `V_ring` from the **strictly causal post-Cayley residual** $h_t^{\mathrm{post\text{-}cayley}}$ (`max_future_grad == 0.0`) stores the evaluated 2-step composition $g_{k,1} g_{k,2}$ at macro definition time.

### 3.2 Controls & Preregistered Kill Gate (`CS-08`)
- **Controls:** `A5_Orda_PostCayley` (`H19a + H19b + post-Cayley V_ring`) vs. `A5_Orda_NullAcute` (pre-Cayley `V_ring`) vs. `A5_Baseline` at `CS-08 <= 0.5%` non-embedding parameter parity, verified `0.0` future gradient leak on CPU before GPU execution.
- **Kill Gate:** `CONFIRMED` iff `A5_Orda_PostCayley` lifts `H16e_M2_A5` from `1.56%` pre-Cayley baseline to **`>= 50.0%` at both `T64` and `T128`** across `3` seeds (`p_Holm < 0.01` vs. pre-Cayley controls) while holding `H16e_M_S3` `T128 >= 92.0%`; otherwise `PARTIAL` or `FALSIFIED`.

---

## 4. Hypothesis `H19d` (`EXP-Q27d`) — `1 KiB` Learned FP16 Channel Fold (`u = alpha * h_L[:256] + beta * h_L[256:]`) Before `FWHT_256 × bent4` + CTA-SMEM-Aggregated Packed `(ded_count << 16) | sec_count` `.sys` Canary

### 4.1 Exact Mechanism & Obstruction (`W11-OBS-17` / `OBS-ORDA-32`)
1. **Full-Width `512 -> 256` Learned Channel Fold (`1 KiB` SMEM/Regs, `0 B` HBM Table):** At `d_model = 512`, raw prefix slicing before tied `FWHT_256 × bent4` drops upper-half `h_L[256:512]` gradients and leaves output logit temperature uncalibrated. Computing $u = \alpha \odot h_L[:256] + \beta \odot h_L[256:512]$ (`512` FP16 scalars = `1,024 B`, `0 B` HBM lookup tables) immediately prior to `FWHT_256 × bent4` routes full 512-channel gradients into all `256` UTF-8 byte logits and calibrates logit scale.
2. **CTA-SMEM-Aggregated Packed `.sys` `[16, 11, 4]` Canary (`<= 1` `RED.E.ADD.STRONG.SYS` / CTA):** In `holosphere_v3_infer_sm86.cu:172–195` (`razor_canary_emit_sys`), per-warp `.sys` atomics contend on one mapped PCIe cacheline during multi-warp undervolt brownouts. Reducing warp `(ded_count, sec_count)` in CTA SMEM first so lane `0` emits at most **one** predicated `.sys` `uint32_t` atomic add `(ded_count << 16) | sec_count` per CTA bounds brownout PCIe traffic to `<= 1` write/CTA (`0` writes when `packed == 0u`) and lets `silisense` separate SEC margin droop from immediate `16 B` $\Pi_{t_0}$ DED rollback in a single host read.

### 4.2 Controls & Preregistered Kill Gate
- **Controls:** (1) Unfolded `FWHT_256 × bent4` (`0 B` params) vs. `1 KiB`-folded `FWHT_256 × bent4` (`512` FP16 params) vs. dense `[260, 512]` `lm_head`; (2) per-warp `razor_canary_emit_sys` vs. CTA-SMEM-aggregated packed `(ded << 16) | sec` canary under synthetic multi-warp SEC+DED fault-storm injection.
- **Kill Gate:** `CONFIRMED` iff (1) both CUDA upgrades compile under `nvcc -arch=sm_86 -Werror` with **`0 B` register spills**, (2) `1 KiB`-folded `FWHT_256 × bent4` improves held-out UTF-8 BPB over unfolded `FWHT_256 × bent4` within `<= +0.5 us/tok` decode latency (`0 B` HBM table reads), AND (3) CTA-SMEM canary emits `0` `.sys` transactions on clean steps, `<= 1` `RED.E.ADD.STRONG.SYS` per CTA under `16`-warp simultaneous fault storms, and preserves `100%` bit-exact `(ded_count << 16) | sec_count` SEC/DED recovery; otherwise `PARTIAL` or `FALSIFIED`.

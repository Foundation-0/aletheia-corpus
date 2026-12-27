# SOP-27 Recursive Why-Peel: `TFP6 -> S_8` Weight-to-Wire Co-Design, `M2` `sm_86` Swizzle, & Rank-$r$ `ExactQZonotope`

**Method:** Future-Back Retrodictive Inversion (`SOP-27`) + `Law 4` Honest Sub-Claim Kills + `Law 5` Stage A->B (`0` floats, `0` search, `3x R4` deterministic stdlib verifier `verify_tfp6_s8_codesign.py`).

---

## 1. Future-Back Anchor & Three `Law 4` Honest Sub-Claim Kills

Before claiming any co-design advantage, `verify_tfp6_s8_codesign.py` tests every candidate against its hardest physical baseline and kills **three** over-broad `T1` claims:

| Sub-Claim Tested | Strongest Baseline | Exact Deciding Fact (`verify_tfp6_s8_codesign.py`) | Verdict |
|---|---|---|---|
| **K1.** "`8`-wire `TFP6 -> S_8` reduces raw switching energy $E$ at all coupling ratios $\lambda_c \ge 0$" | `7`-wire stateful Bus-Invert (`6+1` on Sign-Gray) | At $\lambda_c = 0$ (uncoupled) and $\lambda_c = 1$ (weak coupling), `7w-BI-SignGray` has lower raw $E$ (`2.276` & `6.066` vs `S_8` `3.935` & `6.488`). Exact affine raw-$E$ crossover is `54285167/40131350` ($\approx 1.3527$); `S_8` wins raw $E$ strictly for $\lambda_c \ge 2$ and wins **EDP, Area-EDP, & EDP/wire at all $\lambda_c \in \{1,2,4,6\}$**. | **KILLED for raw $E$ at $\lambda_c \le 1$** |
| **K2.** "Apply row-shift swizzles (`XOR` or `M2`) to packed AoS `264 B` (`66`-word) `WD-CSD v6` structs in SMEM" | Unswizzled `x & 31` on `stride = 66` words | Because $66 = 64 + 2$ (`+8 B` `BScale+RMid`), raw `x & 31` already enjoys natural `+2`-word padding (`2`-way). `2`-digit XOR annihilates `(66*lane >> 5) ^ (2*lane) == 0` on lanes `0..15` (**`16`-way catastrophic resonance**!), `3D-XOR` hits `32`-way, and `M2` hits `8`-way. `WD-CSD v6` MUST stay **SoA (`256 B` `BMinMax` + `4 B` `BScale` + `4 B` `RMid`)**, where `M2` achieves **`1`-way (`0` conflicts)** everywhere! | **KILLED for AoS `264 B`** |
| **K3.** "Affine Zonotopes cure all neural wrapping (`relu^2` / `Q K^T`, arbitrary $r$, merged 4-bit null-space LoRA)" | Quadratic Chebyshev, $r < d_{\text{corr}}$, & merged `NVFP4` | (`O-Z1`) Squaring on $[a,b]$ adds irreducible radius $(b-a)^2/8$ (`[-1,2]^2 -> [-5/4, 4]`); (`O-Z2`) rank $r < d_{\text{corr}}$ loses $(d_{\text{corr}}-r)/d_{\text{corr}}$ of skip cancellation ($r=0 \implies 3^L$ box blowup); (`O-Z3`) merging $\Delta W_\perp$ into 4-bit weights breaks $\Delta W_\perp V_0 = 0$ (`[-1/4, 1/4]` leak vs `[0,0]` unmerged). | **BOUNDED (`3` exact limits)** |

---

## 2. `T1 -> T4` Why-Peel Across Both Pillars

### Pillar A — Why `TFP6 (64) -> S_8 (68)` Beats `6w`, `7w-BI`, `8w-S_8-Lex`, & `8w-FP8` on Coupled Silicon

- **`T1` (Surface Observation):** `TFP6` has $2^6 = 64$ core odd-integer states $\{-63, -61, \dots, +63\}$ (covering `8,192/8,192 = 100%` of real cached `Dory L5.k_proj` weights and `8,191/8,192 = 99.9878%` of `Dory L3.down_proj`), while our spatial-XOR `11`-free `8`-wire bus has $|S_8| = 2 F_9 = 68$ codewords.
- **`T2` (Protocol Mechanism — Zero-Wire In-Band Control):** $68 - 64 = 4$ spare `2C`-safe codewords provide `SPIKE_ESCAPE/Peel2` (losslessly encoding `L3.down_proj`'s single `-69` outlier at `8193/8192 = 1.000122x` cycle cost!), `SYNC_COMMA`, `ZERO_BLOCK_SKIP`, and `FRAME_PARITY` at zero extra wires.
- **`T3` (Circuit Quadratic Form):** Coupled CMOS bus switching energy is the exact path-Laplacian quadratic form
  $$E(u, v; \lambda_c) = \|\Delta x\|_2^2 + \lambda_c \Delta x^T L_{\text{path}, W} \Delta x = d_H(u, v) + \lambda_c \sum_{i=0}^{W-2} (\Delta x_i - \Delta x_{i+1})^2.$$
  Standard 6-bit offset-binary places the two highest-probability near-zero weights (`-1 -> 011111`, `+1 -> 100000`) on antipodal words (`d_H = 6`, opposite-direction transition at bits `4|5` $\implies E = 6 + 4\lambda_c = 22$ at $\lambda_c=4$!). Even `7`-wire Bus-Invert (proved memoryless over $64 \times 64$ pairs by 7-bit complement equivariance!) still permits opposite-direction adjacent transitions (`max_Cc = 4`, $T_{\text{clk}} = 1 + 4\lambda_c = 17$).
  - **`T4` (Bedrock Invariant):** Forbidding `010`/`101` forces $S_8$ words into contiguous `0`/`1` block-runs where parallel wires switch **in the same direction** ($(\Delta x_i - \Delta x_{i+1})^2 = 0$, `max_Cc = 2`, $T_{\text{clk}} = 1 + 2\lambda_c = 9$). Solving the exact QAP on real `Dory L3.down_proj` clusters high-probability near-zero states around `0x00`/`0xFF` low-boundary hubs and automatically expels the four 3-boundary words (`0x39, 0x66, 0x79, 0x99`) into the 4 spare control slots — cutting $\lambda_c=4$ **EDP to `128.418`** (**`2.4754x` over `6w-SignGray`**, **`2.3081x` over `7w-BI-SignGray`**, **`1.6064x` over unoptimized `S_8`**, **`3.7461x` over `8w-FP8`**) and **EDP/wire by `3.3005x` over `6w-SignGray` (`2.6379x` over `7w-BI`)**!

### Pillar B — Why Rank-$r$ `ExactQZonotope` + `DiffEdge` Cures `O-A` (`3^L`) in $O(L \cdot r)$ Zero Search

- **`T1` (Surface Failure):** Stage-by-stage interval boxes `[lo, hi]` forget that skip branch $x_\ell$ and residual branch $f_\ell(x_\ell)$ share the **same** noise realizations $\varepsilon_k \in [-1, 1]$, inflating $y = x - \frac{1}{2}x$ by $3^8 = 6,561\times$ at $L=8$ and $3^{52} \approx 6.46 \times 10^{24}\times$ at $L=52$.
- **`T2` (Relational Fix):** Keeping shared generator IDs $\hat{x} = c_0 + \sum_{k=1}^m g_k \varepsilon_k + \rho \varepsilon_{\text{rem}}$ merges $\hat{x} + (-\frac{1}{2})\hat{x} = (1 - \frac{1}{2})\hat{x}$ algebraically in sorted-merge $O(r)$ time, while `DiffEdge` checks $\sup(\hat{x}_{\ell+1} - \hat{x}_\ell) \le c$ with `0` trunk-norm pollution (and pre-checks `lo > hi` before `QInterval` construction so `bounded_relax` returns `"CONFLICT"` with `0` `ValueError` crashes).
- **`T3 -> T4` (Bedrock Complexity-Precision Duality):** Without rank capping, fresh per-layer quantization symbols grow $m = O(L) \implies O(L^2)$ total ops. Sorting generators and folding the tail into $\rho' = \rho + \sum_{k \notin \text{Top}_r} |g_k|$ (reified as a step-scoped shared symbol across the layer's own skip/residual split before condensing!) preserves $\gamma(\hat{z})$ **identically** while capping cost at **$O(L \cdot r)$** (`1,940` total ops across all `52` `Dory 2.0 4B` layers including `DiffEdge` + loop checks at $r = 8$!), provided $r \ge d_{\text{corr}}$ (`O-Z2`).

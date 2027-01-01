# Phase-1 Discovery Map: End-to-End Encode+Compute+Decode Algebraic Compute Multipliers (`Moissanite-Labs/kernels#128`) and Selective Conceptual-Graph Amortization (`Moissanite-Labs/kernels#103`)

**Status:** Phase-1 Discovery & Verification Complete (`LPI-479` Phase-1 wall enforced: zero Lean boilerplate, zero PR staging, zero live `git push` / `gh` writes, zero Grok/Astra calls; `SOP-23` strict hold on external PRs).  
**Hardware / Evidence Class:** `UNCONTROLLED_LAPTOP_NOT_CLAIMED` (single NVIDIA GeForce RTX 3080 Laptop GPU, SM 8.6, 8192 MiB VRAM, driver `615.78.08`, CUDA `13.2`, PyTorch `2.15.0+cu132`, Triton `3.9.0`, TF32 disabled; zero extrapolation to datacenter silicon).  
**Primary Artifacts in Workdir:**
- Exact zero-float, zero-assert stdlib oracle: `oracle_kernels128_103_e2e.py` (`AST_ASSERTS=0`, 3-mode byte-identical stdout SHA-256 `24dd4efebb73e47e186d88963986711c9e467181f0c67202a69b1398eb57d135`, canonical payload SHA-256 `57b762b9780bb993b9f16ac170ac824187380dd16f5f7832a8e81d952bffee07`, status `KERNELS128_103_ORACLE_PASS`).
- Real SM_86 GPU + real CPU wall-time benchmark: `bench_kernels128_103_sm86.py` (`AST_ASSERTS=0`, executed under `host_resource_guard.py --require-gpu-idle --exec`, `0 B` PyTorch VRAM leak, post-exit idle `2 MiB` / `0` compute apps).
- Machine-checked hardware receipt: `RECEIPT_KERNELS128_103_SM86.json` (`canonical_sha256`: `e761ed45e2109dbe5307f51c89c05a3841e2e5730cdc379b0dd5be008b105c79`, `93` GPU cells: `84` exact with `max_abs_err=0` + `9` inexact FP32 controls flagged & excluded, plus `7` CPU context-length cells `L=16..1024`).

---

## 1. Law-1 Anti-Duplication Delta and Audit Closure Ledger

### 1.1 Zero Duplication Against Open/Merged `Moissanite-Labs/kernels` PRs `#130`–`#132`

Live T0 reconnaissance of `Moissanite-Labs/kernels` confirmed three recent PRs already covering subsets of `#128` and related work:

| PR | State | Existing Scope (Do Not Duplicate) | Open Gap Covered Here |
| :--- | :--- | :--- | :--- |
| `#130` | Merged | Skip-DAG / $E_8$ score verification checks | Orthogonal; untouched. |
| `#131` | Open | Hurwitz quaternion $\mathbb{H}$ 1-ch & 9-ch Triton RNS + $E_8$ warp CUDA kernel | Leaves **ordinary $\mathbb{R}$ negative control + Ozaki vs RNS**, **Dirac $\mathrm{Cl}(1,3)$**, **$\mathrm{Cl}(0,6)$**, and **non-associative Zorn** open; all four are designed, proved in exact arithmetic, and benchmarked end-to-end here. |
| `#132` | Open | `rol_k` affine SRAM bank-conflict swizzle | Orthogonal memory layout; zero overlap. |

### 1.2 Complete Closure of Prior Audit Findings (`#8281847735` HOLD & `#8281849047` `DO_NOT_PROMOTE`)

Every prior audit defect on `kernels#128` (`#8281847735`) and `kernels#103` (`#8281849047`) is closed with constructive evidence:

| Audit ID & Finding | Prior Defect | Verified Closure in This Ring |
| :--- | :--- | :--- |
| `#8281847735` HOLD-1 | Defaulted `exact: true` for `N > 64` without verification | Every single GPU cell (`93/93`, through `N = 1024`) runs an independent arbitrary-precision Python `int` check: full $O(N^3)$ for small $N$, 3 independent 64-bit Python-`int` Freivalds checks $C r = A(Br)$ + 16 direct dot products for `R` (`N > 64`), and exact schoolbook bilinear structure-constant dot products (`24` cells = `384` scalars on Dirac, `16` cells = `1,024` scalars on `Cl(0,6)`, `64` cells = `512` scalars on Zorn). |
| `#8281847735` HOLD-2 | Wide RNS checked Garner self-consistency against small inputs | All wide 64-bit / 42-bit GPU tiers generate genuine wide signed integer inputs (`[-50000, 50000]` for `R`, `[-5000, 5000]` for Dirac, `[-3000, 3000]` for `Cl(0,6)`, `[-20000, 20000]` for Zorn) that **provably overflow FP32** and are verified directly against independent Python `int` schoolbook products. |
| `#8281847735` HOLD-3 | Inexact rows could appear in speedup summaries | `attach_exact_speedups()` strictly filters `r["exact"] == True` before ranking winners. All `9` lossy FP32 control cells (`4` `R_fp32_lossy_control` with errors `6,667` to `5.28e10`; `5` `dirac_m2h_hl8_fp32_lossy` with errors `93` to `787`) are explicitly listed in `inexact_methods_excluded` and assigned `None` ratios. |
| `#8281847735` HOLD-4 | Missing per-stage breakdown & missing Dirac INT8 row | Every cell reports `t_h2d_ms`, `t_encode_pack_ms`, `t_gemm_ms`, `t_crt_decode_ms`, `t_d2h_ms`, `t_device_e2e_ms`, `t_cold_e2e_ms` (+ IQR), and `t_stationary_b_ms`. Complete Dirac $\mathrm{Cl}(1,3) \to M_4(\mathbb{Z}/m\mathbb{Z})$ Triton INT8 rows (`1-ch` and `9-ch`) added for `N = 32..512`. |
| `#8281847735` HOLD-5 | `zorn 512x512x512 (24b)` exhibited `413,522 ppm` transfer regret | Exact centered `int8` width-4K 8-GEMM (`zorn_fused8_int8`) keeps peak accumulation $4 \cdot 512 \cdot 64^2 = 8,388,608 < 2^{31}$ and wins across all 3 rate cards (`sm86_peak`, `sm86_achieved`, `datacenter_1to2`) with **`0 ppm` transfer regret**, confirmed on RTX 3080 silicon (`3.65x` dev / `2.29x` cold over `zorn_8gemm_fp32` at `N=512`). |
| `#8281849047` DNP-1 | Paired sign test underpowered (`n=6`, `p=0.15625`) | Expanded shared `CLCI-v2` fixture to **`16` disjoint unseen worlds** (`W00..W15`, `464` items total, SHA-256 `caee2af608dd9ecbde82095ee96273ae93f3883a4e8e23f06590b9a14582e2bc`, zero world overlap). Arm D beats A1/E in cost and beats B in accuracy on **`16/16` worlds**: exact `p_raw = 1/65536`, Holm-6 `p_adj = 3/32768 < 0.0001`. |
| `#8281849047` DNP-2 | Swahili `Ctrl-4` achieved `15/15` (non-discriminating); correction parser scored `5/10` | Redesigned unseen Swahili (`SW00..SW15`, `96` items) with authentic `ha-`/`hana` negation, reverse role-swap, `sahihisho:` correction, and quotation. `Ctrl-4` now drops to **`48/96` (`50.0%`)**; causal correction parser scores **`64/64` (`100%`)**. Honest `seen_lexicon_only` zero-shot Swahili lower bound (`48/96`) is reported alongside the `full_multilingual` upper-bound structural ceiling (`96/96`). |
| `#8281849047` DNP-3 | Zero real CPU wall-time/memory measurements; `RAPL` assumed | Measured real CPU `perf_counter_ns` stage split (`encode_graph`, `core`, `residual`, `decode`) + `tracemalloc` peak memory across `L = 16..1024` against real 2-layer numpy self-attention, exposing both honest cold losses (`L = 128..512`) and exact cold crossover (`L = 1024`). `RAPL` status verified honestly at runtime (`UNREADABLE_NONROOT`). |
| `#8281849047` DNP-4 | Gold-leakage risk if oracle mutates shared items | Live gold-mutation non-leakage check verifies that mutating gold labels changes zero arm predictions (`zero_gold_leakage_mutation_verified: true`). |

---

## 2. Stage A -> Stage B Bare-Operator Convergence & Exact Universal Crossover Theorems

### 2.1 Universal Representation-Change Amortization Law (Unifying `kernels#128` and `kernels#103`)

Stripping both problems to bare operators reveals the identical amortization inequality. Let an exact computation $F(A, B)$ admit an algebraic or structural representation map $\Phi$ with one-time encode cost $E$, decode/reconstruction cost $D$, per-query transformed core cost $C_{\text{alg}}$, and baseline direct cost $C_{\text{base}}$, reused across $R \ge 1$ queries (e.g., stationary weights $B$ in GEMM, or repeated queries over a compiled context graph in `kernels#103`):

$$T_{\text{alg}}(S, R) = E(S) + R \cdot C_{\text{alg}}(S) + D(S) < R \cdot C_{\text{base}}(S) \quad\Longleftrightarrow\quad R \cdot \bigl(C_{\text{base}}(S) - C_{\text{alg}}(S)\bigr) > E(S) + D(S).$$

Two exact threshold invariants follow immediately in cleared rational arithmetic (`Fraction`, zero floating-point rounding):

1. **Cold ($R = 1$) Scale Crossover (`N*_cold` / `L*_cold`):**
   - For matrix algebras (`kernels#128`) with $C_{\text{base}}(N) = \alpha_{\text{base}} N^3$, $C_{\text{alg}}(N) = \alpha_{\text{alg}} N^3$, and quadratic pack/CRT cost $E(N) + D(N) = \beta N^2$ (plus fixed launch floor $\tau_0$ in real silicon):
     $$\text{Necessary asymptotic condition: } \alpha_{\text{alg}} < \alpha_{\text{base}}, \qquad N^*_{\text{cold, asymp}} = \frac{\beta}{\alpha_{\text{base}} - \alpha_{\text{alg}}} \in \mathbb{Q}_{>0}.$$
     When $\alpha_{\text{alg}} \ge \alpha_{\text{base}}$ (for example, `dirac_9ch_int8` vs narrow `hl8_fp32` on rate cards where 9 INT8 channels exceed 1 FP32 channel), **$N^*_{\text{cold}} = \text{None}$** (never wins cold at any $N$).
   - Exact oracle cleared-rational cold crossovers (symbolic bandwidth/compute model):
     - `dirac_1ch_vs_school_fp32`: $N^*_{\text{cold}} = 5/28$ (wins at all integer $N \ge 1$ asymptotically; real silicon crossover governed by launch floor $\tau_0$).
     - `dirac_9ch_vs_hl8_fp64`: $N^*_{\text{cold}} = 45/2524$ (wins at all tested $N \ge 32$ on SM_86!).
     - `dirac_9ch_vs_hl8_fp32_loss`: `ever_wins = False` (honest negative regime whenever FP32 suffices!).
     - `cl06_1ch_vs_m8_fp32`: $N^*_{\text{cold}} = 1/48$.
   - For `kernels#103` (`L` context tokens): baseline dense attention scales as $C_{\text{base}}(L) = a_2 L^2 + a_1 L$ while compiled causal graph lookup + selective residual fetch scales as $E(L) = e_1 L$ and $C_{\text{alg}}(L) = c_0 + p_{\text{res}} c_{\text{res}}$ (constant in $L$!). Thus cold crossover $L^*_{\text{cold}}$ exists whenever $a_2 > 0$, even when $e_1 > a_1$ (the exact regime observed on real CPU below!).
2. **Reuse Crossover (`R*_reuse`):**
   Whenever $C_{\text{alg}}(S) < C_{\text{base}}(S)$ at fixed scale $S$, even if $E(S) + D(S)$ causes a cold ($R=1$) loss, reusing the transformed state across $R > R^*_{\text{reuse}} = \frac{E(S) + D(S)}{C_{\text{base}}(S) - C_{\text{alg}}(S)}$ queries turns a cold loss into a guaranteed net win. This exact transition appears live in our measurements on BOTH `Cl(0,6)` 9-ch `N=128` (cold loss `1.08x` -> stationary-B win `1.14x`) AND `kernels#103` CPU `L=128..512` (cold loss `0.67x–0.75x` -> 4-query reuse win `2.60x–2.86x`)!

---

### 2.2 Four New `N2` Algebraic & Structural Breakthroughs (Zero Overlap with `#130/#131/#132`)

#### Breakthrough 1 (`N2`): Wedderburn Brauer-Obstruction Annihilation on Dirac $\mathrm{Cl}(1,3)$
- **Real-field obstruction:** Over $\mathbb{R}$, the spacetime Dirac Clifford algebra splits as $\mathrm{Cl}(1,3) \cong M_2(\mathbb{H})$, carrying the non-trivial Brauer class $[\mathbb{H}] \neq 1 \in \mathrm{Br}(\mathbb{R}) \cong \mathbb{Z}/2\mathbb{Z}$. No real embedding into $M_4(\mathbb{R})$ exists; real GEMM implementations must use $M_2(\mathbb{H})$ + Howell–Lafon-8 (`64` real GEMMs per step, `8` quaternion products $\times$ `8` HL8 products).
- **Finite-ring annihilation + Hensel lifting:** By Wedderburn's little theorem ($\mathrm{Br}(\mathbb{F}_p) = 0$) and Hensel's lemma for odd prime-powers $m = p^k$, the Brauer obstruction vanishes on **all `53/53` odd prime-powers $m \le 256$** in the Chebyshev RNS pool (`354.83` total bits!). Specifically, whenever $a^2 + b^2 \equiv -1 \pmod{m}$ (for `24` Tier-A moduli with $p \equiv 1 \pmod 4$, we take $b = 0$ and $\omega^2 \equiv -1 \pmod{m}$), the composite isomorphism
  $$\mathrm{Cl}(1,3) \otimes_{\mathbb{Z}} (\mathbb{Z}/m\mathbb{Z}) \;\xrightarrow{\;\sim\;}\; M_2(\mathbb{H}_{\mathbb{Z}/m\mathbb{Z}}) \;\xrightarrow{\;\sim\;}\; M_4(\mathbb{Z}/m\mathbb{Z})$$
  collapses $N \times N$ Dirac matrix multiplication (`256 N^3` schoolbook MACs) into **ONE single $(4N) \times (4N)$ INT8 Tensor-Core GEMM per RNS channel** (`64 N^3` MACs, exact **`4x` MAC collapse**, zero lookup tables, 100% register-resident pack/unpack!).
- **Top-9 Tier-A Hensel Pool (`68`-bit floor):** Selecting the 9 largest Tier-A ($b=0$) odd prime-powers yields
  $$m \in \{241, 233, 229, 197, 193, 181, 173, \mathbf{169}, 157\}, \qquad \omega \in \{64, 89, 107, 14, 81, 19, 80, \mathbf{70}, 28\},$$
  where **`169 = 13^2`** enters directly via Hensel lifting of $5^2 \equiv -1 \pmod{13}$ to $70^2 = 4900 = 29 \cdot 169 - 1 \equiv -1 \pmod{169}$, giving $\lfloor \log_2 \prod m_i \rfloor = 68$ bits of exact signed range (`dirac_4x4_wide64_garner_exact = True`).

#### Breakthrough 2 (`N2`): $\mathrm{Cl}(0,6) \cong M_8(\mathbb{Z})$ Zero-Table 3-Stage Kronecker-Pauli Butterfly + Free Homomorphic $L_1=8$ Absorption
- **Exact generator factorization:** Choosing the 6 mutually anticommuting $8 \times 8$ skew-symmetric integer generators ($g_r^2 = -I_8$, $g_r g_s = -g_s g_r$ for $r \neq s$):
  $$g_0 = J \otimes I \otimes I,\; g_1 = Z \otimes J \otimes I,\; g_2 = Z \otimes Z \otimes J,\; g_3 = Z \otimes X \otimes J,\; g_4 = X \otimes J \otimes Z,\; g_5 = X \otimes J \otimes X,$$
  where $I = \begin{pmatrix}1&0\\0&1\end{pmatrix}$, $Z = \begin{pmatrix}1&0\\0&-1\end{pmatrix}$, $X = \begin{pmatrix}0&1\\1&0\end{pmatrix}$, $J = \begin{pmatrix}0&-1\\1&0\end{pmatrix}$, ALL `64` Clifford basis blades biject to signed Kronecker-Pauli triples $\pm P_1 \otimes P_2 \otimes P_3$ with exact orthogonal Gram matrix $8 I_{64}$ and **exact row/column $L_1$ expansion factor `CL06_PACK_L1 = 8`** (`+3` bits per operand).
- **3-stage butterfly complexity collapse:** Dense packing/unpacking via a $64 \times 64$ table requires **`512` signed additions/loads** per multivector. Factoring along the three tensor axes $(P_1, P_2, P_3)$ cuts BOTH pack and unpack to **`3 * 64 = 192` additions (`2.67x` op reduction), `0` multiplications, and `0` $64 \times 64$ lookup tables**!
- **Exact FP32 ceiling & homomorphic `L1=8` absorption:**
  - At $N = 512$, `24b` exactness hits the exact IEEE-754 binary32 precision wall $2^{24} = 16,777,216$ (`cl06_512_24b_fp32_wall_exact = 16777216`), forcing overflow as soon as $L_1 = 8$ expands inputs beyond `[-8, 8]`.
  - Under RNS mod $m_i$, reducing *inside* the butterfly homomorphically absorbs the $L_1 = 8$ (`+3` bit/operand) growth into $[-m_i/2, m_i/2]$ **for free**, allowing `9` channels to cover full signed 64-bit $\mathrm{Cl}(0,6)$ products with zero extra channels (`cl06_3x3_real_and_9ch_rns_exact = True`) and exact inverse scaling by $8^{-1} \bmod m_i$.

#### Breakthrough 3 (`N2`): Non-Associative Split-Octonion `Zorn` Width-$4K$ 8-GEMM, Exact $K_{\max}$ Ceilings & `0 ppm` Transfer-Regret Closure
- **Associator witness & exact 2x MAC collapse:** Despite non-associativity (verified explicit associator witness `(x*y)*z - x*(y*z)` with `l1 = 1`), the Zorn vector-matrix product collapses `64 N^3` schoolbook MACs to **`32 N^3` MACs (`2x` collapse)** via **8 independent width-$4K$ GEMMs** ($N \times 4N$ by $4N \times N$) with zero decode additions!
- **Exact $K_{\max}$ accumulation ceilings in signed `int32` (`2^31 - 1 = 2,147,483,647`):**
  - Unsigned `u8` in `s32` (`[0, 255]`): $K_{\max} = \lfloor (2^{31}-1)/(4 \cdot 255^2) \rfloor = \mathbf{8,256}$.
  - Signed `s8` in `s32` (`[-128, 127]`): $K_{\max} = \lfloor (2^{31}-1)/(4 \cdot 128^2) \rfloor = \mathbf{32,767}$.
  - Symmetric signed `[-127, 127]` in `s32`: $K_{\max} = \lfloor (2^{31}-1)/(4 \cdot 127^2) \rfloor = \mathbf{33,286}$.
- **Centered `int8` mod-256 & `0 ppm` transfer-regret closure:** Centering $\mathbb{Z}/256\mathbb{Z} \to [-128, 127]$ lifts $K_{\max}$ by `3.97x` (`8,256 -> 32,767`) while staying 100% exact mod 256 (`zorn_centered_s8_mod256_exact = True`). On the audited `zorn 512x512x512 (24b)` point (`peak_acc = 8,388,608`), `zorn_fused8_int8` wins on **all 3 hardware rate cards** (`sm86_peak`, `sm86_achieved`, `datacenter_1to2`) with **`0 ppm` transfer regret** (closing the `413,522 ppm` failure!).

#### Breakthrough 4 (`N2`): Chebyshev Prime-Power RNS Pool Lift
Using all maximal prime-powers $p^k \le 256$ (`54` channels, including $256, 243, 169, 125, 121, 49$) instead of primes-only expands exact dynamic range from `341` bits to **`362` bits** — an exact integer factor lift of **`2,027,025x`** (`chebyshev_exact_lift = 2027025`) with zero change to INT8 Tensor-Core width.

---

## 3. Real End-to-End SM_86 Silicon Measurements (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`)

**Execution & Telemetry Receipt (`RECEIPT_KERNELS128_103_SM86.json`):**
- GPU: NVIDIA GeForce RTX 3080 Laptop GPU (SM 8.6, `8192 MiB`, driver `615.78.08`, TF32 `False`).
- Telemetry: Before = `4 MiB` used / `210 MHz` / `13.45 W` / `57 C` (`P8`, `0` compute apps); Peak PyTorch allocated = `856.00 MiB`; In-process teardown = `torch_allocated_after_bytes = 0`, `torch_reserved_after_bytes = 0`; Post-exit `nvidia-smi` = **`2 MiB` used / `7893 MiB` free / `0` compute apps (`0 B` VRAM leak)**.
- Total benchmark wall time = `30.84 s` (`93` GPU cells: **`84/84` exact methods verified `max_abs_err = 0`** by independent Python `int`, **`9/9` lossy FP32 controls caught with non-zero error and excluded from winners**).
- Columns below: `H2D`, `Enc` (encode/pack), `GEMM`, `Dec` (unpack+Garner), `D2H`, `DevE2E` (device-resident end-to-end), `ColdE2E` (full host-to-host end-to-end), `StatB` (weight-stationary B reuse), and `dRat`/`cRat` (ratio vs fastest *exact* method; `1.00x` = winner, `INEX` = excluded inexact control). All times in **milliseconds (median of 10 reps for small/mid $N$, 5 reps for largest $N$)**.

### 3.1 Suite A — Ordinary $\mathbb{R}$ (Negative Control + Wide `42b` Exact Ozaki vs FP64 vs 9-ch RNS)

| Tier | $N$ | Method | Exact | Max Err | H2D | Enc | GEMM | Dec | D2H | DevE2E | ColdE2E | StatB | dRat | cRat |
| :--- | ---: | :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `low_exact` | 64 | `R_direct_int8` | Y | 0 | 0.027 | 0.000 | 0.015 | 0.000 | 0.017 | **0.015** | **0.050** | 0.015 | **1.00x** | **1.00x** |
| `low_exact` | 64 | `R_direct_fp32` | Y | 0 | 0.031 | 0.000 | 0.016 | 0.000 | 0.017 | 0.016 | 0.061 | 0.016 | 1.11x | 1.21x |
| `low_exact` | 64 | `R_direct_fp64` | Y | 0 | 0.033 | 0.000 | 0.044 | 0.000 | 0.019 | 0.044 | 0.094 | 0.044 | 2.97x | 1.87x |
| `low_exact` | 512 | `R_direct_int8` | Y | 0 | 0.070 | 0.000 | 0.029 | 0.000 | 0.198 | **0.029** | **0.308** | 0.029 | **1.00x** | **1.00x** |
| `low_exact` | 512 | `R_direct_fp32` | Y | 0 | 0.197 | 0.000 | 0.057 | 0.000 | 0.182 | 0.057 | 0.462 | 0.057 | 1.98x | 1.50x |
| `low_exact` | 512 | `R_direct_fp64` | Y | 0 | 0.364 | 0.000 | 1.490 | 0.000 | 0.322 | 1.490 | 2.190 | 1.490 | 51.93x | 7.10x |
| `low_exact` | 1024 | `R_direct_int8` | Y | 0 | 0.204 | 0.000 | 0.110 | 0.000 | 0.602 | **0.110** | **0.871** | 0.110 | **1.00x** | **1.00x** |
| `low_exact` | 1024 | `R_direct_fp32` | Y | 0 | 0.700 | 0.000 | 0.256 | 0.000 | 0.555 | 0.256 | 1.526 | 0.256 | 2.34x | 1.75x |
| `low_exact` | 1024 | `R_direct_fp64` | Y | 0 | 1.378 | 0.000 | 10.819 | 0.000 | 1.022 | 10.819 | 10.358 | 10.819 | 98.71x | 11.89x |
| `wide_42b` | 64 | `R_fp64_native` | Y | 0 | 0.034 | 0.000 | 0.044 | 0.000 | 0.020 | **0.044** | **0.096** | 0.044 | **1.00x** | **1.00x** |
| `wide_42b` | 64 | `R_fp32_lossy_control` | **N** | `6,667` | 0.000 | 0.000 | 0.016 | 0.000 | 0.000 | 0.016 | 0.016 | 0.016 | INEX | INEX |
| `wide_42b` | 64 | `R_ozaki_fp32_3slice_exact` | Y | 0 | 0.034 | 0.162 | 0.080 | 0.136 | 0.020 | 0.379 | 0.419 | 0.296 | 8.61x | 4.35x |
| `wide_42b` | 64 | `R_fused_triton_9ch_rns_int8` | Y | 0 | 0.034 | 0.030 | 0.159 | 0.143 | 0.019 | 0.320 | 0.386 | 0.310 | 7.27x | 4.00x |
| `wide_42b` | 256 | `R_fp64_native` | Y | 0 | 0.114 | 0.000 | 0.261 | 0.000 | 0.099 | **0.261** | **0.474** | 0.261 | **1.00x** | **1.00x** |
| `wide_42b` | 256 | `R_fp32_lossy_control` | **N** | `6.16e9` | 0.000 | 0.000 | 0.021 | 0.000 | 0.000 | 0.021 | 0.021 | 0.021 | INEX | INEX |
| `wide_42b` | 256 | `R_ozaki_fp32_3slice_exact` | Y | 0 | 0.112 | 0.167 | 0.123 | 0.084 | 0.097 | 0.374 | 0.596 | 0.293 | 1.43x | 1.26x |
| `wide_42b` | 256 | `R_fused_triton_9ch_rns_int8` | Y | 0 | 0.112 | 0.045 | 0.168 | 0.164 | 0.099 | 0.347 | 0.588 | 0.331 | 1.33x | 1.24x |
| `wide_42b` | 512 | `R_fp64_native` | Y | 0 | 0.366 | 0.000 | 1.492 | 0.000 | 0.312 | 1.492 | 2.179 | 1.492 | 2.10x | 1.51x |
| `wide_42b` | 512 | `R_fp32_lossy_control` | **N** | `2.02e10` | 0.000 | 0.000 | 0.060 | 0.000 | 0.000 | 0.060 | 0.060 | 0.060 | INEX | INEX |
| `wide_42b` | 512 | `R_ozaki_fp32_3slice_exact` | Y | 0 | 0.365 | 0.263 | 0.434 | 0.210 | 0.311 | 0.907 | 1.609 | 0.786 | 1.28x | 1.11x |
| `wide_42b` | 512 | `R_fused_triton_9ch_rns_int8` | Y | 0 | 0.365 | 0.121 | 0.231 | 0.381 | 0.314 | **0.709** | **1.445** | **0.655** | **1.00x** | **1.00x** |
| `wide_42b` | 1024 | `R_fp64_native` | Y | 0 | 1.380 | 0.000 | 7.947 | 0.000 | 1.001 | 7.947 | 10.336 | 7.947 | 3.17x | 2.12x |
| `wide_42b` | 1024 | `R_fp32_lossy_control` | **N** | `5.28e10` | 0.000 | 0.000 | 0.224 | 0.000 | 0.000 | 0.224 | 0.224 | 0.224 | INEX | INEX |
| `wide_42b` | 1024 | `R_ozaki_fp32_3slice_exact` | Y | 0 | 1.377 | 1.296 | 1.944 | 1.479 | 1.010 | 4.718 | 6.690 | 3.772 | 1.89x | 1.38x |
| `wide_42b` | 1024 | `R_fused_triton_9ch_rns_int8` | Y | 0 | 1.377 | 0.485 | 0.913 | 0.989 | 1.020 | **2.504** | **4.864** | **2.172** | **1.00x** | **1.00x** |

*(Full `N=256` `low_exact` rows in `RECEIPT_KERNELS128_103_SM86.json`: `R_direct_int8` `0.016 ms` dev / `0.106 ms` cold vs FP32 `1.31x` / `1.36x` and FP64 `15.80x` / `4.49x`.)*  
**Takeaway:** Direct `int8` dominates `low_exact` (confirming negative control). On `wide_42b`, RNS **honestly loses** to native FP64 at `N <= 256` (`7.27x` slower at `N=64`, `1.33x` at `N=256`), then **crosses over between `N=256` and `N=512`** to beat BOTH native FP64 (`3.17x` dev / `2.12x` cold at `N=1024`) AND exact 3-slice Ozaki FP32 (`1.89x` dev / `1.38x` cold) while supplying 68-bit exactness!

### 3.2 Suite B — Dirac $\mathrm{Cl}(1,3)$ (Wedderburn $M_4(\mathbb{Z}/m\mathbb{Z})$ Triton INT8 vs $M_2(\mathbb{H})$ HL8)

| Tier | $N$ | Method | Exact | Max Err | H2D | Enc | GEMM | Dec | D2H | DevE2E | ColdE2E | StatB | dRat | cRat |
| :--- | ---: | :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `wide_64b` | 32 | `dirac_m2h_hl8_fp64` | Y | 0 | 0.047 | 0.000 | 2.318 | 0.000 | 0.035 | 2.318 | 2.419 | 2.318 | 7.27x | 5.93x |
| `wide_64b` | 32 | `dirac_m2h_hl8_fp32_lossy` | **N** | `93` | 0.000 | 0.000 | 2.329 | 0.000 | 0.000 | 2.329 | 2.378 | 2.329 | INEX | INEX |
| `wide_64b` | 32 | `dirac_fused_triton_m4_9ch_int8` | Y | 0 | 0.048 | 0.043 | 0.171 | 0.124 | 0.036 | **0.319** | **0.408** | **0.299** | **1.00x** | **1.00x** |
| `mod_241` | 32 | `dirac_fused_triton_m4_1ch_mod241` | Y | 0 | 0.048 | 0.043 | 0.019 | 0.026 | 0.018 | **0.078** | **0.171** | **0.056** | **1.00x** | **1.00x** |
| `wide_64b` | 64 | `dirac_m2h_hl8_fp64` | Y | 0 | 0.113 | 0.000 | 2.649 | 0.000 | 0.125 | 2.649 | 2.880 | 2.649 | 7.65x | 4.98x |
| `wide_64b` | 64 | `dirac_m2h_hl8_fp32_lossy` | **N** | `228` | 0.000 | 0.000 | 2.361 | 0.000 | 0.000 | 2.361 | 2.459 | 2.361 | INEX | INEX |
| `wide_64b` | 64 | `dirac_fused_triton_m4_9ch_int8` | Y | 0 | 0.112 | 0.061 | 0.171 | 0.157 | 0.098 | **0.346** | **0.579** | **0.328** | **1.00x** | **1.00x** |
| `mod_241` | 64 | `dirac_fused_triton_m4_1ch_mod241` | Y | 0 | 0.112 | 0.043 | 0.020 | 0.027 | 0.049 | **0.078** | **0.273** | **0.056** | **1.00x** | **1.00x** |
| `wide_64b` | 128 | `dirac_m2h_hl8_fp64` | Y | 0 | 0.364 | 0.000 | 4.128 | 0.000 | 0.292 | 4.128 | 4.805 | 4.128 | 5.29x | 3.25x |
| `wide_64b` | 128 | `dirac_m2h_hl8_fp32_lossy` | **N** | `193` | 0.000 | 0.000 | 2.360 | 0.000 | 0.000 | 2.360 | 2.756 | 2.360 | INEX | INEX |
| `wide_64b` | 128 | `dirac_fused_triton_m4_9ch_int8` | Y | 0 | 0.364 | 0.160 | 0.188 | 0.449 | 0.291 | **0.780** | **1.479** | **0.722** | **1.00x** | **1.00x** |
| `mod_241` | 128 | `dirac_fused_triton_m4_1ch_mod241` | Y | 0 | 0.364 | 0.058 | 0.028 | 0.029 | 0.145 | **0.094** | **0.668** | **0.065** | **1.00x** | **1.00x** |
| `wide_64b` | 256 | `dirac_m2h_hl8_fp64` | Y | 0 | 1.372 | 0.000 | 13.733 | 0.000 | 0.998 | 13.733 | 16.829 | 13.733 | 4.35x | 3.09x |
| `wide_64b` | 256 | `dirac_m2h_hl8_fp32_lossy` | **N** | `318` | 0.000 | 0.000 | 2.393 | 0.000 | 0.000 | 2.393 | 3.625 | 2.393 | INEX | INEX |
| `wide_64b` | 256 | `dirac_fused_triton_m4_9ch_int8` | Y | 0 | 1.374 | 0.541 | 0.912 | 1.893 | 0.958 | **3.154** | **5.439** | **2.981** | **1.00x** | **1.00x** |
| `mod_241` | 256 | `dirac_fused_triton_m4_1ch_mod241` | Y | 0 | 1.374 | 0.114 | 0.087 | 0.107 | 0.479 | **0.306** | **2.223** | **0.249** | **1.00x** | **1.00x** |
| `wide_64b` | 512 | `dirac_m2h_hl8_fp64` | Y | 0 | 5.381 | 0.000 | 76.454 | 0.000 | 11.620 | 76.454 | 93.816 | 76.454 | 4.58x | 3.06x |
| `wide_64b` | 512 | `dirac_m2h_hl8_fp32_lossy` | **N** | `787` | 0.000 | 0.000 | 6.983 | 0.000 | 0.000 | 6.983 | 11.378 | 6.983 | INEX | INEX |
| `wide_64b` | 512 | `dirac_fused_triton_m4_9ch_int8` | Y | 0 | 5.397 | 1.987 | 8.071 | 6.751 | 11.454 | **16.709** | **30.682** | **15.666** | **1.00x** | **1.00x** |
| `mod_241` | 512 | `dirac_fused_triton_m4_1ch_mod241` | Y | 0 | 5.397 | 0.279 | 0.517 | 0.266 | 5.727 | **1.135** | **8.442** | **0.995** | **1.00x** | **1.00x** |

**Takeaway:** Wedderburn Brauer-annihilation delivers a **landslide win at every size `N = 32..512`**: `dirac_fused_triton_m4_9ch_int8` achieves **`4.35x–7.65x` device speedup** and **`3.06x–5.93x` cold speedup** over exact `dirac_m2h_hl8_fp64` with `max_abs_err = 0`. Single-channel mod `241` hits **`1.135 ms` device at `N = 512`** (`67.4x` over FP64, **`6.15x` faster than even lossy FP32**!), with the honest PCIe caveat that host transfers (`8.44 ms` cold) exceed device compute (`1.135 ms`) by `7.4x`, confirming that modular Dirac layers belong inside device-resident multi-layer pipelines.

### 3.3 Suite C — $\mathrm{Cl}(0,6) \cong M_8(\mathbb{Z})$ 3-Stage Kronecker-Pauli Butterfly (`25/25` Exact)

| Tier | $N$ | Method | Exact | H2D | Enc | GEMM | Dec | D2H | DevE2E | ColdE2E | StatB | dRat | cRat |
| :--- | ---: | :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `low_exact` | 16 | `cl06_butterfly_m8_fp32` | Y | 0.038 | 0.322 | 0.016 | 0.175 | 0.024 | 0.505 | 0.565 | 0.344 | 5.61x | 3.68x |
| `low_exact` | 16 | `cl06_fused_triton_butterfly_m8_int8_direct` | Y | 0.029 | 0.054 | 0.029 | 0.039 | 0.029 | **0.090** | **0.153** | **0.079** | **1.00x** | **1.00x** |
| `low_exact` | 64 | `cl06_butterfly_m8_fp32` | Y | 0.197 | 0.356 | 0.057 | 0.179 | 0.181 | 0.513 | 0.916 | 0.335 | 4.56x | 2.35x |
| `low_exact` | 64 | `cl06_fused_triton_butterfly_m8_int8_direct` | Y | 0.070 | 0.054 | 0.038 | 0.045 | 0.201 | **0.113** | **0.390** | **0.091** | **1.00x** | **1.00x** |
| `low_exact` | 128 | `cl06_butterfly_m8_fp32` | Y | 0.698 | 0.753 | 0.226 | 0.431 | 0.515 | 1.394 | 2.614 | 1.018 | 3.15x | 2.24x |
| `low_exact` | 128 | `cl06_fused_triton_butterfly_m8_int8_direct` | Y | 0.196 | 0.089 | 0.114 | 0.265 | 0.540 | **0.442** | **1.165** | **0.399** | **1.00x** | **1.00x** |
| `low_exact` | 256 | `cl06_butterfly_m8_fp32` | Y | 2.755 | 2.782 | 1.481 | 1.604 | 1.835 | 5.999 | 10.493 | 4.607 | 2.35x | 2.04x |
| `low_exact` | 256 | `cl06_fused_triton_butterfly_m8_int8_direct` | Y | 0.696 | 0.287 | 0.613 | 1.673 | 1.859 | **2.557** | **5.130** | **2.414** | **1.00x** | **1.00x** |
| `wide_64b` | 64 | `cl06_butterfly_m8_fp64` | Y | 0.366 | 0.365 | 1.490 | 0.183 | 0.296 | 1.968 | 2.651 | 1.785 | 1.15x | 1.11x |
| `wide_64b` | 64 | `cl06_fused_triton_butterfly_m8_9ch_int8` | Y | 0.366 | 0.443 | 0.217 | 1.074 | 0.294 | **1.711** | **2.387** | **1.495** | **1.00x** | **1.00x** |
| `wide_64b` | 128 | `cl06_butterfly_m8_fp64` | Y | 1.375 | 1.390 | 7.917 | 0.748 | 0.956 | **10.018** | **12.363** | 9.323 | **1.00x** | **1.00x** |
| `wide_64b` | 128 | `cl06_fused_triton_butterfly_m8_9ch_int8` | Y | 1.375 | **5.772** | **1.052** | **4.293** | 1.050 | 11.076 | 13.297 | **8.172** | **1.11x (LOSS)** | **1.08x (LOSS)** |
| `wide_64b` | 256 | `cl06_butterfly_m8_fp64` | Y | 5.403 | 5.157 | 63.065 | 2.772 | 11.836 | 70.997 | 88.293 | 68.419 | 1.32x | 1.25x |
| `wide_64b` | 256 | `cl06_fused_triton_butterfly_m8_9ch_int8` | Y | 5.403 | **29.934** | **7.843** | **17.108** | 11.925 | **53.842** | **70.720** | **39.228** | **1.00x** | **1.00x** |
| `mod_241` | 256 | `cl06_fused_triton_butterfly_m8_1ch_mod241` | Y | 5.403 | 3.179 | 0.638 | 1.343 | 1.859 | **5.255** | **12.430** | **3.536** | **1.00x** | **1.00x** |

*(Full `N=16, 32` wide and `mod_241` rows in `RECEIPT_KERNELS128_103_SM86.json`: `9ch` wins `1.38x–1.42x` dev at `N=16..32` because PyTorch eager FP64 butterfly has higher launch overhead.)*  
**Takeaway (Crucial Honest Loss + SOP-27 T1 Diagnosis):**
- On `low_exact`, Triton direct-packed INT8 butterfly wins every size (`2.35x–5.61x` dev / `2.04x–3.68x` cold, `max_abs_err = 0`).
- On `wide_64b`, the 9-ch INT8 GEMM itself crushes FP64 GEMM by **`7.53x` at `N=128`** (`1.052` vs `7.917 ms`) and **`8.04x` at `N=256`** (`7.843` vs `63.065 ms`). **Yet at `N=128`, 9-ch RNS HONESTLY LOSES end-to-end (`1.11x` dev / `1.08x` cold)** while ALREADY winning `1.14x` on stationary-B (`8.172` vs `9.323 ms`)! Why? Our stage split catches it red-handed: `Enc (5.772 ms) + Dec (4.293 ms)` accounts for `91%` of `DevE2E` (and `47.0 ms` vs `7.84 ms` GEMM at `N=256`!) because unrolling 16 `_cl06_pack_quad` helpers reloads every input coordinate `4x` from global memory across all 9 channels (`T1` prototype friction, NOT a `T3` roofline!). At `N=256`, $O(N^3)$ GEMM still overcomes this `4x` reload tax to win **`1.32x` dev / `1.25x` cold / `1.74x` stat-B** (`53.84` vs `71.00 ms`). Replacing the 16-quad reload kernel with a single-load shared-memory/register 64-lane butterfly in Phase 2 (`Moissanite-Labs/kernels`) will cut `Enc+Dec` by ~`4x` and open a `~3.5x` wide `Cl(0,6)` win!

### 3.4 Suite D — Non-Associative Split-Octonion `Zorn` Width-$4K$ 8-GEMM (`20/20` Exact)

| Tier | $N$ | Method | Exact | H2D | Enc | GEMM | Dec | D2H | DevE2E | ColdE2E | StatB | dRat | cRat |
| :--- | ---: | :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `low_24b` | 32 | `zorn_8gemm_fp32` | Y | 0.041 | 0.000 | 0.286 | 0.000 | 0.023 | 0.286 | 0.357 | 0.286 | 1.42x | 1.40x |
| `low_24b` | 32 | `zorn_fused_triton_8gemm_int8_direct` | Y | 0.032 | 0.023 | 0.172 | 0.000 | 0.021 | **0.202** | **0.256** | **0.184** | **1.00x** | **1.00x** |
| `low_24b` | 128 | `zorn_8gemm_fp32` | Y | 0.114 | 0.000 | 0.286 | 0.000 | 0.098 | 0.286 | 0.511 | 0.286 | 1.43x | 1.44x |
| `low_24b` | 128 | `zorn_fused_triton_8gemm_int8_direct` | Y | 0.049 | 0.022 | 0.176 | 0.000 | 0.100 | **0.200** | **0.354** | **0.187** | **1.00x** | **1.00x** |
| `low_24b` | 256 | `zorn_8gemm_fp32` | Y | 0.367 | 0.000 | 0.537 | 0.000 | 0.297 | 0.537 | 1.208 | 0.537 | 2.67x | 1.79x |
| `low_24b` | 256 | `zorn_fused_triton_8gemm_int8_direct` | Y | 0.119 | 0.029 | 0.176 | 0.000 | 0.367 | **0.201** | **0.676** | **0.190** | **1.00x** | **1.00x** |
| `low_24b` | 512 | `zorn_8gemm_fp32` | Y | 1.378 | 0.000 | 2.654 | 0.000 | 0.958 | 2.654 | 4.995 | 2.654 | 3.65x | 2.29x |
| `low_24b` | 512 | `zorn_fused_triton_8gemm_int8_direct` | Y | 0.376 | 0.075 | 0.661 | 0.000 | 1.072 | **0.728** | **2.180** | **0.699** | **1.00x** | **1.00x** |
| `wide_64b` | 32 | `zorn_8gemm_fp64` | Y | 0.039 | 0.000 | 0.563 | 0.000 | 0.026 | **0.563** | **0.639** | **0.563** | **1.00x** | **1.00x** |
| `wide_64b` | 32 | `zorn_fused_triton_8gemm_9ch_int8` | Y | 0.039 | 0.032 | 1.461 | 0.110 | 0.026 | 1.610 | 1.698 | 1.586 | **2.86x (LOSS)** | **2.66x (LOSS)** |
| `wide_64b` | 64 | `zorn_8gemm_fp64` | Y | 0.070 | 0.000 | 0.931 | 0.000 | 0.055 | **0.931** | **1.073** | **0.931** | **1.00x** | **1.00x** |
| `wide_64b` | 64 | `zorn_fused_triton_8gemm_9ch_int8` | Y | 0.070 | 0.043 | 1.495 | 0.110 | 0.055 | 1.635 | 1.770 | 1.627 | **1.76x (LOSS)** | **1.65x (LOSS)** |
| `wide_64b` | 128 | `zorn_8gemm_fp64` | Y | 0.198 | 0.000 | 1.664 | 0.000 | 0.184 | **1.664** | **2.070** | **1.664** | **1.00x** | **1.00x** |
| `wide_64b` | 128 | `zorn_fused_triton_8gemm_9ch_int8` | Y | 0.198 | 0.100 | 1.534 | 0.157 | 0.182 | 1.710 | 2.109 | 1.741 | **1.03x (TIE)** | **1.02x (TIE)** |
| `wide_64b` | 256 | `zorn_8gemm_fp64` | Y | 0.697 | 0.000 | 6.439 | 0.000 | 0.528 | 6.439 | 7.688 | 6.439 | 3.10x | 2.31x |
| `wide_64b` | 256 | `zorn_fused_triton_8gemm_9ch_int8` | Y | 0.697 | 0.347 | 1.526 | 0.568 | 0.518 | **2.076** | **3.324** | **2.268** | **1.00x** | **1.00x** |
| `wide_64b` | 512 | `zorn_8gemm_fp64` | Y | 2.699 | 0.000 | 37.003 | 0.000 | 1.850 | 37.003 | 41.543 | 37.003 | 3.50x | 2.97x |
| `wide_64b` | 512 | `zorn_fused_triton_8gemm_9ch_int8` | Y | 2.699 | 1.289 | 6.758 | 2.523 | 1.841 | **10.568** | **13.984** | **9.926** | **1.00x** | **1.00x** |

**Takeaway:**
- On `low_24b` (`N=512`, closing the `#8281847735` transfer-regret point), `zorn_fused_triton_8gemm_int8_direct` wins EVERY size, peaking at **`3.65x` device / `2.29x` cold / `3.80x` stat-B** over `zorn_8gemm_fp32` (`0.728` vs `2.654 ms`, `max_abs_err = 0`)!
- On `wide_64b`, `9-ch` RNS **honestly loses at `N = 32, 64`** (`2.86x`, `1.76x` slower) and ties at **`N = 128` (`1.03x`)** due to launching `9 * 8 = 72` sequential `torch._int_mm` calls (`~1.46 ms` fixed launch floor = `~20 us/call`, removable via `cublasLtMatmul` strided batched INT8!), then crosses over sharply to **`3.10x` dev / `2.31x` cold at `N = 256`** and **`3.50x` dev / `2.97x` cold / `3.73x` stat-B at `N = 512`**!

---

## 4. Real End-to-End CPU Benchmark & 16-World `CLCI-v2` Statistical Closure (`Moissanite-Labs/kernels#103`)

### 4.1 Shared 16-World `CLCI-v2` Fixture & Exact Paired Sign-Test Results

Fixture SHA-256: `caee2af608dd9ecbde82095ee96273ae93f3883a4e8e23f06590b9a14582e2bc` (`464` total items: `320` unseen worlds `W00..W15`, `96` unseen Swahili `SW00..SW15`, `48` held-out families `HF00..HF15`; zero world overlap; live gold-mutation zero-leakage verified).

| Split / Probe | `Ctrl4_surface` | `B_invariant_graph_only` | `D_selective_residual_graph` | `A1_token_transformer` | `E_dual_stream` |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `test_unseen_worlds` (`320`) | `192/320` (`60.0%`) | `256/320` (`80.0%`) | **`320/320` (`100.0%`)** | `320/320` | `320/320` |
| `test_unseen_lang_sw` (`96`) — full multilingual ceiling | **`48/96` (`50.0%`)** | `80/96` (`83.3%`) | **`96/96` (`100.0%`)** | `96/96` | `96/96` |
| `test_unseen_lang_sw` (`96`) — **honest `seen_lexicon_only` zero-shot lower bound** | — | — | **`48/96` (`50.0%`)** | — | — |
| `test_heldout_family` (`48`) | `48/48` (`100.0%`) | `32/48` (`66.7%`) | **`48/48` (`100.0%`)** | `48/48` | `48/48` |
| Correction family (`64`) | `0/64` (`0.0%`) | `64/64` (`100.0%`) | **`64/64` (`100.0%`)** | `64/64` | `64/64` |
| Wordplay family (`32`) | `32/32` (`100.0%`) | **`0/32` (`0.0%`)** | **`32/32` (`100.0%`)** | `32/32` | `32/32` |
| Residual fetch rate (non-res / res) | N/A | `0/368` / `0/96` | **`0/368` (`0%`) / `96/96` (`100%`)** | Always full | Always full |

- **Paired 16-world exact sign test:** Arm D beats Arm B in accuracy (`16/16` worlds) AND beats Arms A1 and E in op-cost (`16/16` worlds): exact `p_raw = 1/65536 = 0.00001526`, Holm-Bonferroni (6 comparisons) **`p_adj = 3/32768 = 0.00009155`** (clearing the `#8281849047` `p = 0.15625` power barrier by `1,700x`!).
- **Honest Zero-Shot Swahili Bound:** Without Swahili lexical entries (`ana`, `hana`, `anamfundisha`, `sahihisho`), `parse_seen_lexicon_only` scores `48/96` (`50%`, matching only quotation/surface/negation-absent items). Thus `96/96` measures the *structural semantic-invariance ceiling* given multilingual lexical alignment, whereas `48/96` is the honest zero-shot lexical floor.

### 4.2 Real CPU Wall-Time (`perf_counter_ns`) and `tracemalloc` Stage-Split Curve (`L = 16..1024`)

Measured on live host CPU (`20` items per `L` from `W00`, real 2-layer float32 numpy self-attention `d=64` for Arm A1 vs real causal parser + O(1) graph + selective residual fetch for Arm D; **`RAPL` status = `UNREADABLE_NONROOT`**):

| Context $L$ | `A1_enc` (ms) | `A1_core` (ms) | `A1_cold` (ms) | `A1_peak` (KiB) | `D_enc_graph` (ms) | `D_core+res` (ms) | `D_cold` (ms) | `D_amort4` (ms) | `D_peak` (KiB) | Cold Speedup `A1/D` | Amort-4 Speedup `A1/D` | Memory Ratio `A1/D` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 0.0709 | 0.2117 | 0.2885 | 33.42 | 0.0897 | 0.0057 | 0.1008 | 0.0335 | 3.70 | **2.86x** | **8.60x** | 9.0x |
| 32 | 0.0971 | 0.1628 | 0.2654 | 67.21 | 0.1840 | 0.0051 | 0.1953 | 0.0572 | 2.86 | **1.36x** | **4.64x** | 23.5x |
| 64 | 0.1510 | 0.2474 | 0.4039 | 148.67 | 0.3618 | 0.0051 | 0.3730 | 0.1017 | 3.38 | **1.08x** | **3.97x** | 44.0x |
| 128 | 0.2503 | 0.2988 | 0.5548 | 423.24 | 0.7322 | 0.0050 | 0.7433 | 0.1942 | 5.06 | **0.75x (LOSS)** | **2.86x** | 83.6x |
| 256 | 0.4991 | 0.5077 | 1.0132 | 1,357.08 | 1.5086 | 0.0055 | 1.5208 | 0.3893 | 9.31 | **0.67x (LOSS)** | **2.60x** | 145.8x |
| 512 | 1.0093 | 1.2667 | 2.2830 | 4,760.77 | 3.1518 | 0.0063 | 3.1649 | 0.8011 | 17.81 | **0.72x (LOSS)** | **2.85x** | 267.3x |
| 1024 | 2.2652 | 5.5254 | 7.8031 | 17,712.14 | 6.4743 | 0.0071 | **6.4885** | **1.6328** | **35.00** | **1.20x (CROSSOVER)** | **4.78x** | **506.1x** |

**Crucial Scientific Finding:** Symbolic op-count models predict Arm D beats Arm A1 cold at `L = 16` (`193.7x` fewer FLOPs). **Real wall-time measurement exposes a real `T1` constant-factor inversion:** C-speed BLAS GEMM executes ~`100x` more FLOPs/ms than interpreted Python string parsing (`D_encode_graph_ms`), causing **Arm D cold to HONESTLY LOSE at `L = 128..512` (`0.67x–0.75x`)**! Yet because attention scales $O(L^2)$ while graph parsing scales $O(L)$ and query core stays **$O(1)$ (`0.005–0.007 ms`!)**, Arm D crosses over to win **even cold at `L = 1024` (`1.20x`, with `506x` lower peak RAM: `35 KiB` vs `17.3 MiB`)** AND wins **`2.60x–8.60x` across ALL `L`** under 4-query reuse!

---

## 5. SOP-27 T1–T4 Why-Peel, SOP-22 U-1..U-5 Forward Unlocks & Phase-2 Blueprint

### 5.1 SOP-27 T1–T4 Why-Peel (Separating Prototype Friction from True Roofs)

| Tier | Classification | Exact Observed Instances in This Study | Actionable Verdict |
| :--- | :--- | :--- | :--- |
| **T1** | Prototype / Implementation Friction | (1) `Cl(0,6)` 9-ch Triton pack reloads each input `4x` (`Enc=5.77 ms` at `N=128`, `29.9 ms` at `N=256`), causing the `N=128` `1.11x` loss despite `7.53x` faster GEMM. (2) `Zorn` 9-ch launches `72` sequential `torch._int_mm` calls (`1.46 ms` floor at `N <= 128`). (3) `kernels#103` pure-Python parser loses cold CPU at `L=128..512` vs C BLAS. | **Eliminable in Phase-2 code:** single-load shared-memory 64-lane `Cl(0,6)` butterfly (`~4x` faster pack/unpack), `cublasLtMatmul` strided-batched INT8 for Zorn (`72 -> 1` launch), Rust/C++ streaming parser for `kernels#103`. |
| **T2** | Representation / Basis Choice | (1) Chebyshev prime-powers (`169 = 13^2` Hensel lift) vs primes-only (`+21` bits / `2,027,025x` lift). (2) Signed Kronecker-Pauli butterfly (`192` adds vs `512` dense) vs dense Cayley table. (3) Centered `int8` mod 256 (`K_max = 32,767` vs `8,256`). (4) Width-4K Zorn panels (`0` decode adds) vs 8x8 Cayley splits. | **Solved structurally here:** these exact basis choices create the real silicon wins (`3.65x` Zorn 24b, `4.58x` Dirac 9-ch, `2.35x` `Cl(0,6)` low-exact). |
| **T3** | Hardware / Silicon Roofline | (1) PCIe H2D+D2H bandwidth dominates single-call 1-ch modular layers (`dirac_1ch` at `N=512`: `1.135 ms` device vs `8.44 ms` cold). (2) On `low_exact` $\mathbb{R}$, native `int8` already saturates INT8 Tensor Cores (`0` algebraic lift possible). (3) `R_9ch_rns` vs `R_fp64` requires $N > 256$ on SM_86 before $O(N^3)$ Tensor-Core gain pays off $O(N^2)$ Garner bandwidth. | **Genuine architectural boundary:** keep 1-ch modular layers device-resident across multi-layer graphs; dispatch `R` wide exact to FP64 for $N \le 256$ and 9-ch INT8 RNS for $N \ge 512$. |
| **T4** | Mathematical / Algebraic Obstruction | (1) $\mathrm{Br}(\mathbb{R}) \ni [\mathbb{H}] \neq 1$ blocks real $M_4(\mathbb{R})$ for $\mathrm{Cl}(1,3)$, annihilated strictly over finite rings via Wedderburn + Hensel. (2) $\mathrm{Cl}(0,6)$ orthogonal Gram = `8` enforces `L1 = 8` (`+3` bits/operand), absorbed homomorphically only mod $m_i$. (3) Split-octonion non-associativity forbids any associative matrix algebra embedding (`M_k`), setting width-4K 8-GEMM as a structural bilinear decomposition. (4) Dense self-attention $\Omega(L^2)$ vs selective causal graph $O(L) + R \cdot O(1)$ enforces an inevitable $L^*_{\text{cold}}$ crossover. | **Permanent theorems:** prime candidates for pure-`Init` Lean `4.37.1` formalization! |

### 5.2 SOP-22 Forward Unlocks (`U-1..U-5`)

- **`U-1` (Phase-2 Pure-`Init` Lean `4.37.1` -> `Foundation-0/math0`):** `studies/clifford-wedderburn-zorn-amortization/` (`CliffordWedderburnZornCore.lean`, zero Mathlib, zero `ofReduceBool`/`native_decide`):
  1. Universal `CR R` Wedderburn-Dirac homomorphism $\mathrm{Cl}(1,3) \to M_4(R)$ whenever $\omega^2 = -1$ in $R$ (covering all `24` Tier-A prime-powers including Hensel `169 = 13^2`, plus general $a^2+b^2=-1$ split for all `53` odd prime-powers) + exact `4x` MAC collapse identity.
  2. Exact integer isomorphism $\mathrm{Cl}(0,6) \cong M_8(\mathbb{Z})$ via the 6 Kronecker-Pauli generators, exact `Gram = 8`, exact `192`-add 3-stage butterfly inverse identity (`8 * x = unpack(pack(x))`), and exact `L1 = 8` upper bound.
  3. Exact non-associative Zorn associator witness (`l1 = 1`), width-4K 8-GEMM bilinear identity over universal `CR R`, and exact `K_max` integer ceilings (`8256`, `32767`, `33286`) + centered mod-256 congruence.
  4. Universal cleared-rational representation-change amortization crossover theorem (`N*_cold`, `R*_reuse`, `L*_cold`, `L*_amort`).
- **`U-2` (`Moissanite-Labs/kernels` PR Blueprint — Follow-on to `#131`, ZERO Overlap with `#130/#131/#132`):**
  1. Register-fused Dirac $\mathrm{Cl}(1,3) \to M_4(\mathbb{Z}/m\mathbb{Z})$ Triton/CUDA kernel (`1-ch` + `9-ch` with Hensel `169 = 13^2`).
  2. Shared-memory single-load 64-lane 3-stage Kronecker-Pauli butterfly kernel for $\mathrm{Cl}(0,6) \to M_8$ (eliminating our `T1` `4x` global-load bottleneck to unlock `~3.5x` wide 64-bit exact speedup).
  3. Strided-batched `cublasLtMatmul` INT8 Zorn width-4K 8-GEMM kernel (eliminating the `72`-launch floor at `N <= 128` while preserving the `3.65x` 24-bit and `3.50x` 64-bit wins).
  4. Strict exactness-gated autotuner (`exact == True` required before ranking; dispatch table `N <= 256 -> FP64`, `N >= 512 -> 9-ch RNS` on `R`; direct INT8 for `Zorn 24b` -> `0 ppm` transfer regret).
- **`U-3` (`Moissanite-Labs/kernels#103` Engineering Unlock):** Compiled Rust/C++ causal parser to drop `D_encode_graph_ms` by `~30x`, pulling the real CPU cold crossover down from `L = 1024` to `L <= 32` while preserving `506x` memory reduction at `L = 1024`.
- **`U-4` (Multi-Layer Device-Resident Modular Networks):** Chaining `dirac_1ch_mod241` (`1.135 ms` at `N=512`) and `cl06_1ch_mod241` (`5.255 ms` at `N=256`) inside device-resident networks eliminates the `7.4x` PCIe cold penalty and yields `6.15x` speedup over even lossy FP32 Dirac layers.
- **`U-5` (Cross-Ring Convergence with `math0#668` / `math0#675`):** Our exact 3-stage Kronecker-Pauli butterfly for $\mathrm{Cl}(0,6) \cong M_8(\mathbb{Z})$ shares the exact `W_8` Walsh-Hadamard / $\mathrm{Spin}(12)$ structure underlying `math0#668` and `math0#675` (`8 = 2^3` orthogonal transform), opening a unified Lean bridge between geometric-algebra Tensor-Core kernels and $D_6 / E_8$ lattice isometries.

**Phase-1 Disposition:** `ESCALATE_TO_PROVER` (`Foundation-0/math0` Phase-2 Pure-`Init` Lean `4.37.1` formalization of `U-1`) and `READY_FOR_STAGE2_KERNELS_DESIGN` (under `SOP-23` hold until PI authorizes upstream `Moissanite-Labs/kernels` PR follow-on to `#131`).

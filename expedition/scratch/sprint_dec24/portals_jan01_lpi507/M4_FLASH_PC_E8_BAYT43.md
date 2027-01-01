# M4 Flash Report — `flash-pc-e8-bayt` (LPI-507 · Phase E8 · Bayt #43)

**Agent:** `flash-pc-e8-bayt` (`mistral-5-0-flash`, secondary cross-family explorer; ZERO Grok, ZERO Astra, WEIGHTS=0)
**Date:** 2027-01-01 · **Ring:** LPI-507 (`portals_jan01_lpi507`)
**Inputs read:** `ASTRA_ULTRA_PC_DAG_PHASE_E8.md`, `DISCOVERY_MAP_N6_SHTUKA_PC_PHASEATTN.md`, `GRAND_CONVERGENCE_ATLAS_JAN01_LPI505_507.md`, local `bayt-al-hikma` notes/issues (read-only), Weft-Loom #104 / Kernels #103/#128 cached bodies, and the primary-source cache (`raw_t0/phase_attn/repo/` v9 patch + `cartridge.py` + `lattices.py`) for line-level verification.
**Method:** independent zero-shared-code Python (NumPy only, CPU only, **0 bare asserts** — every check recorded via a `check()` receipt). Scripts + JSON receipts:

| Artifact | SHA-256 (prefix) |
|---|---|
| `flash_pc_skipdag.py` / `flash_pc_skipdag.json` | `9cfe633879b4e98d` / `4e350fffc2744ebc` |
| `flash_e8_codec.py` / `flash_e8_codec.json` | `6ddc0a527a7b6e23` / `a1802f1ed94e29ba` |

---

## 1. Skip-DAG Predictive Coding Pareto Frontier (`EMPIRICAL_TOY_VERIFIED`, 437/437 checks pass)

Independent reimplementation of the A4–A6 clock: tick = one synchronous heavy-ball update using $Bv$ then $B^\top(Bv)$, $B=S^{-1}DS$, band $[m,M]$ from the **SVD of the triangular factor** $B$ (never a rounded Gram), exact equilibrium $e^*=B^{-\top}b_v$ by back substitution, $T$ = 1 + last tick with max componentwise relative error $>10^{-4}$ on the $n$ body errors, **certified** by running to the exact band guard $E_t\|e^*\|\le\tau\min_i|e^*_i|$, $E_t=(1+(1+\rho)t)\rho^t$. First signal must equal BFS distance (root→node 0 along child→parent edges) + 1 — verified on every graph. Theorem 1 ($R\sqrt{\kappa(G)}\ge\|F\|$, $\|F\|=\|D^{-1}\|_2=1/\sigma_{\min}(D)$) verified on **every** configuration (437 checks, 0 failures).

### 1.1 Exact reproduction of the A6 headline (n = 256)

| Graph | States | Edges | $\kappa$ | $R\sqrt{\kappa}$ | $\|F\|$ | HB band | Cheb band | **T** | First signal | $2\cdot$edges$\cdot T$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Serial sum ÷ n | 256 | 255 | 106654.71 | 326.58 | 163.29 | 2920 | 1618 | **1964** | 256 | 1001640 |
| Direct binary mean | 511 | 510 | 21.19 | 4.60 | 2.73 | 30 | 23 | **30** | 9 | 30600 |
| Corrected skip $q=.5$ + tree | 511 | 765 | 22.38 | 4.73 | 2.82 | 31 | 24 | **32** | 9 | 48960 |
| Plain $q=.5$ + tree | 511 | 765 | 31.35 | 5.60 | 3.33 | 38 | 28 | **36** | 9 | 55080 |
| Plain $q=1$ + tree (unit) | 511 | 765 | 212740.98 | 461.24 | 230.62 | 4208 | 2284 | **2867** | 9 | 4386510 |
| Normalized $1/\sqrt2$ tree | 511 | 510 | 142.67 | 11.94 | 6.06 | 86 | 60 | **71** | 9 | 72420 |

**Every number matches the report exactly** (κ to 5e-3 rel., T exact): serial **1964 → corrected skip 32 ticks** (61.4×) vs **unit-gain 2867**; edge applications 1001640 → 48960 (20.5×) vs 4386510. Scaling table reproduced exactly: serial $T$ = 126/249/494/984/1964, corrected = 25/27/29/30/32, unit = 177/348/706/1389/2867 for $n=16..256$. Same-function control verified independently: serial-sum, direct-mean and corrected-skip all compute exactly $\mathrm{mean}(\theta)$ with **uniform body gradients $1/n$** (max dev < 1e-12), via the telescope $\sum_j w_j q^{j-i}=1$ with $w_j=1-q$ ($j<n-1$), $w_{n-1}=1$. Fork–join counterexample κ = 458.2/987.9/2064.2/4238.3/8614.5 ($n=16..256$, report: 458/988/2064/4238/8614) — arrival is fast (depth $\log n$), settling is $\Theta(n)$, confirming A4 counterexample 2.

### 1.2 Radix-$k$ sweep ($k=2,3,4$) — corrected same-function skip-DAGs (my extension)

Construction generalized to $k$-ary mean trees (reducer coefficient $1/k$, first-level edge $(1/k)w_j$, $n=k^h$): root still computes exactly $\mathrm{mean}(\theta)$ with uniform $1/n$ gradients (verified per config). Tree operator norm $\|M_t\|\le 1/\sqrt{k}$ **shrinks** with $k$ while depth $h=\log_k n$ shrinks too.

| $k$ | $n$ | depth | states | $\kappa$ | $R\sqrt\kappa$ | $\|F\|$ | **T** | first | Cheb |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 64 / 256 / 1024 | 6/8/10 | 127/511/2047 | 19.60/22.38/24.50 | 4.43/4.73/4.95 | 2.66/2.82/2.93 | **29/32/35** | 7/9/11 | 22/24/25 |
| 3 | 81 / 243 / 729 | 4/5/6 | 121/364/1093 | 11.21/11.70/12.11 | 3.35/3.42/3.48 | 2.22/2.25/2.26 | **21/23/24** | 5/6/7 | 17/17/17 |
| 4 | 64 / 256 | 3/4 | 85/341 | 10.14/10.29 | 3.19/3.21 | 2.12/2.14 | **20/20** | 4/5 | 16/16 |
| 2 (unit $q=1$) | 256 | 8 | 511 | 212740.98 | 461.24 | 230.62 | **2867** | 9 | 2284 |
| 3 (unit $q=1$) | 243 | 5 | 364 | 145906.65 | 381.98 | 189.65 | **2374** | 6 | 1892 |
| 4 (unit $q=1$) | 256 | 4 | 341 | 141963.70 | 376.78 | 188.39 | **2360** | 5 | 1866 |
| 2 ($q=0.8$) | 256 | 8 | 511 | 84.57 | 9.20 | 5.11 | **57** | 9 | 46 |
| 3 ($q=0.8$) | 243 | 5 | 364 | 82.55 | 9.09 | 5.05 | **55** | 6 | 45 |
| 4 ($q=0.8$) | 256 | 4 | 341 | 81.91 | 9.05 | 5.03 | **55** | 5 | 45 |

**Findings:** (a) at matched $n\approx256$, minimal ticks fall monotonically with radix: **32 (k=2) → 23 (k=3) → 20 (k=4)**, with $R\sqrt\kappa$ falling 4.73 → 3.42 → 3.21 and first signal 9 → 6 → 5 (= depth+1, verified); (b) $T$ scales **logarithmically in $n$** at fixed $k$ (k=2: 29/32/35 for $n$=64/256/1024) — the A5 $\Theta(\log n)$ local-readout claim; (c) **radix does NOT rescue unit transport**: $q=1$ stays at $\kappa\sim1.4$–$2.1\times10^5$, $T\sim2400$–$2900$ for all $k$ — the bottleneck is the non-contractive body, not tree shape (confirms the A6 unit-gain control); (d) damping the body ($q=0.8$) degrades gracefully and uniformly across radices ($T\approx55$–$57$).

### 1.3 Damped skip-DAG schedules

**Serial damping $q$** (same-function preserved for all $q<1$, $k=2$, $n=256$): $T$ = 31/30/32/36/57/118/239/953 and $\kappa$ = 21.25/21.50/22.38/28.56/84.57/360.21/1453.28/21292.87 for $q$ = 0.20/0.35/0.50/0.65/0.80/0.90/0.95/0.99; $R\sqrt\kappa$ = 4.61 → 145.92, $\|F\|$ = 2.74 → 73.33. Flat optimum near $q\in[0.2,0.5]$, then superlinear blow-up as $q\to1$ — the contractive margin $1-q$ is the resource.

**Reducer damping $(p,1-p)$** (function-changing probe, $q=0.5$ body): row norm $r=\sqrt{p^2+(1-p)^2}$ = 0.7071/0.7211/0.7616/0.8246/0.9055/0.9513 for $p$ = 0.5/0.6/0.7/0.8/0.9/0.95 gives $\kappa$ = 22.38/23.69/28.53/39.78/64.40/86.57 and $T$ = 32/34/37/46/62/91 — **monotone degradation away from the mean tree** $p=1/2$ (which minimizes $r$), consistent with the A5 bound $\kappa\le[(1+q)(1+r)/((1-q)(1-r))]^2$.

### 1.4 Gauge sweep → Pareto map of minimal ticks vs dynamic-range ratio $R\sqrt{\kappa(G)}$

Geometric gauge $\sigma_i=R^{i/(L-1)}$ over all $L$ states ($\mathrm{cond}(S)=R$); for the serial chain this **is** the A2 upper-bound construction (every transformed link norm $R^{-1/(L-1)}$). A2 empirical values reproduced: serial κ = 106655 ($R=1$) → 6861 ($R=256$) → **16.66** ($R=e^{127.5}$), tracking the predictor $1+L/(1+\ln R)$ (256 → 40.0 → 3.0 vs actual $\sqrt\kappa$ 326.6 → 82.8 → 4.08, same order).

| Family | $R$ | $\kappa(G)$ | $R\sqrt\kappa$ | $\|F\|$ | **T** | first |
|---|---:|---:|---:|---:|---:|---:|
| serial unit | 1 | 1.067e5 | 326.6 | 163.29 | 1964 | 256 |
| serial unit | 256 | 6861 | 21205 | 163.29 | 612 | 256 |
| serial unit | $e^{127.5}$ | 16.66 | 9.6e55 | 163.29 | 266 | 256 |
| corrected k=2 | 1 | 22.38 | 4.73 | 2.82 | 32 | 9 |
| corrected k=2 | 256 | 12.89 | 919.2 | 2.82 | 27 | 9 |
| corrected k=2 | $e^{127.5}$ | 5.18 | 5.4e55 | 2.82 | 24 | 9 |
| corrected k=4 | 1 | 10.29 | 3.21 | 2.14 | 20 | 5 |
| corrected k=4 | 256 | 8.65 | 753.1 | 2.14 | 19 | 5 |
| corrected k=4 | $e^{127.5}$ | 4.19 | 4.8e55 | 2.14 | 18 | 5 |

(Full 30-point table in `flash_pc_skipdag.json` → `gauge_pareto`; Theorem 1 bound $R\sqrt\kappa\ge\|F\|$ holds at every point; $\|F\|$ is gauge-invariant as required.)

**Pareto reading:** (a) For the **serial chain**, buying κ with range is a bad trade for the conserved product: $R\sqrt\kappa$ *grows* ~linearly in $R$ (326 → 21205 at $R=256$) while $T$ improves only 1964 → 612 — first-signal latency (256 ticks) and the componentwise guard dominate, so even $R=e^{127.5}$ (κ=16.66!) leaves $T=266\gg32$; (b) for the **corrected skip-DAG**, κ slightly *decreases* with $R$ and $T$ is nearly gauge-insensitive (32→27→24 for k=2; 20→19→18 for k=4) across 55 decades of $R$ — the clock is governed by tree depth + contractive margin, not by the gauge; (c) the **Pareto frontier is dominated by corrected skip-DAGs everywhere**: e.g. at $R\sqrt\kappa\approx470$–520, corrected k=2 ($R=128$) takes $T=27$ vs serial ($R=2$) $T=1528$ — a 57× tick gap at matched conserved product. Minimal tick count vs $R\sqrt{\kappa(G)}$ is therefore **not** a monotone tradeoff curve for skip-DAGs: the frontier is flat in $R\sqrt\kappa$ (T ≈ 18–32 over $R\sqrt\kappa\in[3,10^3]$) and only the serial/unit families pay ticks proportional to $\sqrt\kappa$.

---

## 2. E8 / `H128` + Null-Code Codec Repair (`EMPIRICAL_TOY_VERIFIED`)

Independent reimplementation: 240 unit $E_8$ roots in the $D_8\cup(D_8+\tfrac12\mathbf 1)$ convention (112 type-A $\pm e_i\pm e_j/\sqrt2$, 128 type-B $(\pm\tfrac12)^8/\sqrt2$ even-minus-parity; root count, unit norm, and inner products $\in\{0,\tfrac12,1\}$ all verified), normalized Sylvester $H_{64},H_{128}$, pooled LS shared scale $d=\sum z_i/16$ in float16 (18 B / 128 dims), null-code repair (index 240 = zero vector; sort scores, pick $k$ maximizing $S_k^2/k$, $d=S_k/k$ on winners). Primary-source line checks: v9 patch **line 1855** `return 0.6801f;` and **line 4093** `alpha = 0.6801f;` (with `1.4704f` at lines 1846/4049, comment `1/(1-0.3199)`); `cartridge.py` `quantize_phase_e8` = 2 B fp16 $d$ + 16 uint8 root indices over 240-entry LUT (slots 240–255 free); `lattices.py:make_randomized_hadamard` = `signs[:,None]*H` (row signs).

### 2.1 Isolated-outlier energy loss — verified exactly (all 128 axes)

| Codec | $\alpha_x$ | scores | stored $d$ (fp16) | decoded slope | NMSE | $k$ |
|---|---:|---|---:|---:|---:|---:|
| paired $H_{64}\oplus H_{64}$, shared | **0.5** (all 128, exact) | eight $1/\sqrt8$, eight 0 | 0.1767578125 (= fp16($\sqrt2/8$)) | 0.4999465914 | 0.5000000057 | 16 |
| $H_{128}$, shared | **1.0** (exact) | sixteen $1/4$ | 0.25 | 1.0000000000 | 1.3e-32 | 16 |
| paired $H_{64}$, **null-code** | **1.0** (exact) | eight $1/\sqrt8$, eight 0 | 0.353515625 (fp16($1/\sqrt8$)) | 0.99989 | ~1e-8 | **8** |
| $H_{128}$, null-code | 1.0 | sixteen $1/4$ | 0.25 | 1.0 | 1.3e-32 | 16 (= shared) |

The 50% loss is reproduced **exactly** (Cauchy–Schwarz ceiling $\alpha_x\le1/2$ for the paired-64 layout attained by exact active directions): half the fitted energy goes to the empty half. $H_{128}$ (one extra normalized butterfly across halves) and the null-code repair (drop the 8 empty blocks, $k=8$ maximizes $S_k^2/k=1$) **both recover the impulse to fp16-scale precision at the same 18-byte footprint**. Per-pool weak improvement of null ≥ shared verified on 4096 random pools (min diff ≥ −1e-12), as proved in B3.

### 2.2 Parity forensics (B1/B2) — independently verified

- Plain Sylvester $H_{64}$: **512/512** column 8-chunks have even minus-parity and are **exact type-B root directions** (max $|u\cdot r|=1$).
- Row-sign randomization (`signs[:,None]*H`, output-signed orientation): odd-chunk count is a **multiple of 64** (band parity is column-independent) and equals $64\cdot\sum$band-parities — my independent seed (20260401) gave band parities [0,1,1,0,0,0,0,0] → **128/512 odd**, exactly N6's fixture draw ($B=2$, $p=\binom82/256=28/256$), confirming the Binomial(8,½)-per-column structure.
- Input-signed orientation ($HD_sx$, WGSL path): **0/512** odd — global per-column sign flips 8 entries, parity-invariant. "Keep random signs on the input" is safe; only output-signed paths need the repair.
- Even-parity repair ($s_{8c+7}=\prod_{r<7}s_{8c+r}$ per band): **0/512** odd, matrix still orthogonal — zero per-token cost fix for output-signed implementations.

### 2.3 $\alpha_{16}=0.681021576136055\ldots$ vs `0.6801f` — verified

- Exact pooled-$\chi_8$ law re-derived independently: $\alpha_m=\frac{a_2}{m}+\frac{m-1}{m}\frac{(\mathbb ER)^2}{8}a_1^2$ with $(\mathbb ER)^2/8=\frac{1225\pi}{4096}=\frac{11025\pi}{36864}=0.93956323257995525320\ldots$ (rational identity `Fraction(1225,4096)==Fraction(11025,36864)` verified; Γ-function value $\sqrt2\,\Gamma(9/2)/\Gamma(4)$ matches to 1e-15).
- With the certified $a_1=0.84960492575058079908$, $a_2=0.72329201492633945126$ (50-digit Decimal arithmetic): $\alpha_{16}=0.68102157613605505263\ldots$, $\alpha_8=0.68383960538874067921$, $\alpha_\infty=0.67820354688336942606$, $1/\alpha_{16}=1.4683822584208686$, $1/\sqrt{\alpha_{16}}=1.2117682362650329$ — all match the report table; $\alpha_{16}$ agrees with the certified interval $[0.68102157613605505264,\ldots65]$ to the 20-significant-digit precision of the input constants (gap $<10^{-20}$).
- **`0.6801f` gap verified exactly:** float32(0.6801) = 0.6801000237464905; gap = **0.000921552389564595** (report: 0.000921552389565). Patch `1.4704f` = 1.4703999757766724 vs exact $\beta_{\text{mean}}=1/\alpha_{16}=1.4683822584$; free-energy excess at $\sigma_0^2=2$: exact $\Delta F=0.46838$ nats vs patch-implied 0.47037 (paper's +0.4704).
- Monte Carlo ($2^{20}$ samples, seed 507): $a_1=0.849528$, $a_2=0.723159$ (certified 0.849605/0.723292, within 5e-4). Direct pooled-codec simulation on $2^{18}$ Gaussian 128-blocks through $H_{128}$: mean $\alpha_x=0.681028$, regression slope 0.681034 (certified 0.681022, within 3e-4); **null-code mean 0.682474, paired gain +0.001446** (report: +0.00143933) — the null-code gain on Gaussian pools is real and matches.

### 2.4 Synthetic heavy-tailed & outlier-spiked LLM KV/weight blocks (20,000 blocks/regime, 4 codecs)

| Regime (20k blocks) | Codec | mean α | mean NMSE | spike rel. err | top-1% energy retained |
|---|---|---:|---:|---:|---:|
| Gaussian (control) | paired H64 shared | 0.6811 | 0.3189 | — | — |
| Gaussian | H128 shared | 0.6811 | 0.3189 | — | — |
| Gaussian | paired H64 null | 0.6825 | 0.3175 | — | — |
| Gaussian | H128 null | 0.6826 | 0.3174 | — | — |
| Heavy-tailed (lognormal channels) | paired H64 shared | 0.6697 | 0.3303 | — | — |
| Heavy-tailed | H128 shared | **0.7013** | 0.2987 | — | — |
| Heavy-tailed | paired H64 null | 0.6919 | 0.3081 | — | — |
| Heavy-tailed | H128 null | **0.7030** | 0.2970 | — | — |
| Outlier-spiked (1–3 coords @ 10–50× RMS) | paired H64 shared | 0.6633 | 0.3367 | 0.4577 | **0.5034** |
| Outlier-spiked | H128 shared | 0.7574 | 0.2426 | 0.3158 | 0.6613 |
| Outlier-spiked | paired H64 null | **0.7940** | 0.2060 | 0.3205 | **0.7951** |
| Outlier-spiked | H128 null | 0.7680 | 0.2320 | 0.3117 | 0.6898 |
| Heavy + spiked | paired H64 shared | 0.6646 | 0.3354 | 0.4229 | 0.4901 |
| Heavy + spiked | H128 shared | 0.7189 | 0.2811 | 0.3366 | 0.5629 |
| Heavy + spiked | paired H64 null | **0.7291** | 0.2709 | 0.3556 | 0.6324 |
| Heavy + spiked | H128 null | 0.7250 | 0.2750 | 0.3337 | 0.5816 |

Reading: on **isotropic Gaussian** blocks both mixings are equivalent (orthogonal mixing of iid Gaussian = iid Gaussian chunks; mean α ≈ α₁₆ = 0.681 for both, null gain +0.0014 as in §2.3) — the mixing choice only matters on **anisotropic** data. On **outlier-spiked** blocks the paired-H64 shared scale retains only **50.3% of top-1% energy** (the isolated-outlier 50% loss, now measured on realistic spiked blocks, spike rel. err 0.458); **H128 raises this to 66.1%** and the **null-code to 79.5%** (α 0.663 → 0.757 → 0.794) — for isolated spikes the null-code is the stronger repair, while on **diffuse heavy-tailed** anisotropy H128 leads (0.701 vs 0.692) and H128+null is best overall (0.703). All 52 checks pass.

### 2.5 Exact integration points — `Moissanite-Labs/kernels` & `silic0n`

**`Moissanite-Labs/kernels`:**
1. **v9 patch encode/decode path** (lines 318–371, 872–934, 2446–2477; constants at 1846–1855, 4049, 4093): replace paired-$H_{64}$ mixing with full $H_{128}$ = one extra normalized FWHT stage across the two 64-halves — update query, inverse, fusion and cartridge shifter **together**; restrict to homogeneous 128-aligned fields of the `128+384+128` layout; avoid crossing rotary/NoPE boundaries.
2. **LUT slots 240–255** (currently zero in the v9 patch): reserve index 240 as the null codeword; CPU bit decoder + Python LUT (`cartridge.py` `E8_LUT`, `_build_e8_lut_f32`) need a versioned update; encode adds a 16-element sort + prefix-sum argmax (branchless sorting network, same 18 B footprint).
3. **Constants:** replace `0.6801f`→ certified $\alpha_{16}$ (float32 nearest 0.68102158) and `1.4704f`→ $1/\alpha_{16}=1.46838226$ at lines 1855/4093/1846/4049; re-estimate per-head slope and partition bias on a matched workload before production change (B4 caveat: Gaussian regression constant ≠ softmax partition correction).
4. **kernels#103/#128 cost instrumentation:** charge the extra FWHT stage + null-code sort in the e2e cost profiler (encode→pack→GEMM→decode, cold vs repeated); `#127` Cl(0,6)/E8 INT8 paths supply the parity-preserving sign tables (even-parity repair = precomputed 8th sign per band, zero per-token ops).
5. **Parity repair** for any output-signed path: precompute $s_{8c+7}=\prod_{r<7}s_{8c+r}$ per 8-sign band (verified 0/512 odd, orthogonal).

**`silic0n` (`ClocklessPareto`):** the skip-DAG tick reduction (1964→32, and 32→20 at radix 4) maps directly onto clockless asynchronous update schedules — local stopping tolerance $\tau$ with $T=\Theta(\log n)$ ticks means idle-vertex shutdown saves ~30% of updates (ScalingPC §5 clockless $p=0.25$ result) at matched quality; the HB clock = zero-temperature BAOAB with mass $\mathcal M=\Pi^{-1}$ (A7 duality) gives the thermostat hook for `Arbiter1`/`diffusion#11`; null-code decode (16-sort + prefix argmax) is branchless and silicon-friendly; gauge-insensitivity of skip-DAG ticks (§1.4) means the clockless schedule is robust to per-vertex scale drift — a property the serial chain does **not** have ($T$ 1964→266 only after $R=e^{127.5}$).

---

## 3. `Foundation-0/bayt-al-hikma#43` — CLCI-Bench v0.1: exact mathematical & computational specification for a shared cross-language conceptual-invariance benchmark

### 3.1 Local evidence reviewed (read-only)
Issue #43 body (cached `lpi494_weft104_bayt43_kernels103_128/raw_t0/bayt_al_hikma_43_body.md`); local neon_t0 notes (`bayt_lexicon.md` — root/wazn nonconcatenative morphology, dotless **rasm** strictly inflates Rényi-2 collision $C_2(\text{rasm})/C_2(\text{raw})=1.014$–$1.291\times$ on 12/12 SHA-256-pinned treatises: haytham_manazir, sina_shifa_phys, sina_qanun, nafis_tashrih, battani_zij, biruni_masudi, biruni_asturlab, tusi_majisti, biruni_zilal, biruni_awtar, thabit_niqumakhus, biruni_jamahir; $B=250$ shuffle nulls, Holm–Bonferroni, lemma-shuffle nulls, distance-matched controls, live-recount vs standalone-replay, preregistered hypotheses, honest N0 default; `bayt_continuum.md`, `bayt_mesh.md`); the independent CPU audit **HOLD** (`pr_staging/COMMENT_BAYT_43_AUDIT_HOLD.md`: fixture `bayt43_items.jsonl` 13,100 items, splits train_worlds 5,112 / val_worlds 1,704 / test_unseen_worlds 1,704 / test_heldout_family 1,960 / test_unseen_lang_sw 2,620; H1–H6 confirmed — invariant-only decoder loss 100% on 1,000 quotation/wordplay rows vs 0% with residuals, concept-graph false-merge 100% on those couples vs 0/5,750 C-distinguished, lossy signed-sum false-merge 500/500 vs 0/500 reversible; **HOLD reasons:** (i) test_unseen_worlds reuses all 21 train template families, (ii) Swahili rows reuse 15 train world ids with new surfaces, (iii) two downstream evals generated separate fixtures); Weft-Loom #104 body (arms A–F, task types, adversarial minimal pairs, hold out worlds AND template families, preregistration, Pareto quality-vs-compute, ≥5 paired seeds, promotion gates); Kernels #103 comment (representation arms after extraction/action gates; full-path cost instrumentation; shared CPU fixture first).

### 3.2 Formal ontology (mathematical core)
- **Semantic world:** finite typed structure $w=(E,\mathrm{Rel},Q,T,M)$: entities $E$; typed relations $R\subseteq E^{\mathrm{ar}(R)}$ with role labels (agent/patient/instrument/theme/location); quantity literals $Q$ (value, unit, uncertainty interval); temporal structure $T$; modality/evidentiality annotations $M$ (asserted/inferred/reported/contested/hedged). Tasks are queries $\varphi_t(w)$ in families $t\in\{$relational, entailment, numerical, multi-hop recall, contradiction, correction, quotation$\}$.
- **Concept hypergraph:** $C(w)=(V,H,\tau)$, typed nodes $V=E\cup$Rel-instances$\cup Q\cup T\cup$**Operator-nodes** (negation, quantifier+scope, modality, evidentiality — first-class), typed hyperedges $H\subseteq V^*$ labeled (relation, role-tuple). Oracle graphs are ceilings only, never deployable gold.
- **Surface realization:** stochastic $\sigma_{L,\kappa}:w\to S_L$ per language $L$ and composition family $\kappa$; paraphrase cloud $\Pi(w)=\{s:\mathrm{world}(s)=w\}$; native-authored items enter with $\kappa=\text{native}$.
- **Representation maps (measured objects):** $\rho_{\text{raw}}$ (tokens), $\rho_{\text{morph}}$ (language-specific: root+wazn / lemma+sandhi-split / character+classifier / lemma+case / morpheme chain / tone+word), $\rho_{\text{graph}}$ (annotated $C(w)$, oracle ceiling), $\rho_{\text{latent}}=E(s)=(C,R)$ learned split (Weft-Loom #104).
- **Inference operators:** $\hat I_t(\rho)$ — shared task heads per arm.

### 3.3 Exact metrics (pre-registered)
- **Survival** (joint correctness + agreement on same-world pairs): $\mathrm{Surv}_t(\rho;L,L')=\Pr[\hat I_t(\rho(s))=\hat I_t(\rho(s'))=\varphi_t(w)\mid s\in\sigma_L(w),s'\in\sigma_{L'}(w)]$ — reported separately for cross-language translation pairs and same-language paraphrase pairs.
- **False-merge** on adversarial minimal pairs (negation, role swap, quantifier, scope, time, evidentiality, ambiguous pronoun): $\mathrm{FM}_t(\rho)=\Pr[\hat I_t(\rho(s))=\hat I_t(\rho(s'))\mid w\ne w']$ — target ≈0; 100% on quotation/wordplay couples is the *expected* invariant-only failure (H1).
- **Loss decomposition:** $L_{\text{lex}}$ = 1 − morphological edge overlap (the 34–46%/68–73% instrument readings, recomputed per language pair) vs $L_{\text{sem},t}=1-\mathrm{Surv}_t$; hypothesis H-lex-sem: $L_{\text{lex}}\gg L_{\text{sem}}$ possible (root-coarsening reversal) — test per cell, never assume.
- **Collision:** Rényi-2 $C_2(\rho)=\sum_x p_\rho(x)^2$ per language per representation (extends the local rasm methodology cross-lingually; detects representation-level false merges before any task head).
- **Invariance matrix:** cells (language pair × representation × operator class) with Surv/FM/$C_2$, paired bootstrap 95% CIs (≥5 paired seeds for learned arms), Holm–Bonferroni across cells, $B=250$ label-shuffle nulls, leave-one-annotator-out sensitivity.
- **Primary outcome (with Kernels #103):** Pareto frontier of task quality vs end-to-end FLOPs/latency/peak memory/energy **per correct answer**, charging encoder/parser, graph construction, state/edge bytes, core compute, residual storage/access, output realization, prefill/decode; quality at equal cost and cost at matched quality; no claim from compression ratio, translation quality, or oracle graphs alone.

### 3.4 Seven-tradition matrix (mathematical corpora)

| Tradition | Type | Expression-specific operators (to measure) | Mathematical corpus candidates |
|---|---|---|---|
| Arabic | nonconcatenative root-pattern, i'rab, dotless rasm | root coarsening, wazn derivation, rasm homography | al-Khwarizmi, al-Biruni, Thabit ibn Qurra, Ibn al-Haytham (12 local pinned treatises) |
| Sanskrit | fusional + sandhi + samāsa + vibhakti | sandhi merges, compound segmentation, case syncretism | Āryabhaṭīya, Brāhmasphuṭasiddhānta, Śulba-sūtras |
| Chinese | isolating, classifiers, topic-comment | classifier choice, topic shift, character polysemy | Nine Chapters, Qin Jiushao, Zhu Shijie |
| Greek | fusional inflection + article, free word order | case vs word order, article definiteness | Euclid *Elements*, Archimedes, Diophantus *Arithmetica* |
| Quechua | agglutinative chains + evidentiality suffixes | evidentiality (direct/inferential/reportative), suffix chains | colonial arithmetic/catechism — contested → qualitative only |
| Yoruba | tonal + serial verbs | tone (lexical+grammatical), serial-verb role assignment | modern math-ed texts; Ifá numerical structures — contested → qualitative only |
| Latin | fusional case, free word order | case syncretism, word-order freedom | Fibonacci *Liber Abaci*, Latin Euclid, Newton *Principia* |

**Survive-candidates** (must be typed nodes in every $\rho$): entity identity, role/argument structure, numerical values+units+uncertainty, quantifier scope, negation scope, conditional/temporal structure, equivalence relations, algorithm I/O semantics, evidentiality/modality **when task-relevant**. **Disappear-candidates** (expression-specific): root-pattern shape, sandhi phonology, classifier choice, case marking per se, tone per se — **unless** they carry task-relevant meaning, in which case they must be promoted to conceptual nodes (issue #43: a feature encoding conceptual meaning is not expendable because another language encodes it differently).

### 3.5 Fixture schema (JSONL, ONE shared file + SHA-256 manifest consumed by ALL downstream evals — fixes HOLD iii)
Fields: `item_id, world_id, split, family_id, language, script, surface, paraphrase_group_id, adversarial_pair_id, concept_hypergraph{nodes[{id,type,label,uncertainty}], hyperedges[{id,type,role_tuple,members}]}, task{family,query,answer,answer_type}, annotation{annotator_ids, adjudicator_id, iaa_kappa, status: gold|uncertain|contested}, provenance{source, license, sha256, native_authored}, controls{is_quotation, is_wordplay}`.
**Split discipline (fixes HOLD i–ii): disjointness at three independent levels** — (a) `world_id`: no world crosses splits; (b) `family_id`: no composition/template family crosses splits (test_unseen_worlds must draw on held-out families, or add a joint test_unseen_world_and_family split); (c) language: a held-out language appears in exactly one split AND uses held-out world_ids AND held-out family_ids. No sentence crosses splits. Separate fixture generation by downstream evals is a protocol violation.

### 3.6 Annotation protocol
Dual independent annotation; third-party adjudication; IAA (Cohen's κ / Krippendorff's α) per (language × node type) with CIs; contested interpretations flagged `status=contested` with **uncertainty retained, never flattened into gold**; classical/scientific passages are qualitative tests only where annotations are defensible; native-authored items required per language (translation-only corpora are a confound).

### 3.7 Arms and controls (shared with Weft-Loom #104 / Kernels #103)
(A) raw-token baseline; (B) strict invariant-only ($C$ only, tokens discarded before reasoning); (C) residual retained separately for output only; (D) selective/adaptive residual access (count selection+lookup+recompute); (E) dual stream; (F) non-graph compressed latent at matched bottleneck; plus $\rho_{\text{morph}}$ baseline and oracle-graph ceiling (diagnostic only). **Failure controls:** exact quotation + wordplay (invariant-only MUST fail — pre-registered H1: 100% loss, residual arms ≈0%); false-merge controls on C-distinguished couples (≈0 expected); shuffled-graph and pivot-translation controls. **Promotion gate:** reproducible held-out reasoning-quality-per-compute improvement without material scope-sensitive loss, matched baseline, equal information access; otherwise report the negative result and name the specific semantic content removed.

### 3.8 Governance
Corpus/language analysis stays in `bayt-al-hikma`; inference arms in Weft-Loom #104; hardware cost instrumentation in Kernels #103; permissive licenses only (public-domain classics, CC-BY); CPU-scale first, no new external spending; **no claim of universal invariant representation, semantic superiority of any language, or realized compute advantage without the matched reasoning experiment**; pre-register splits/seeds/metrics/hypotheses with explicit falsification criteria before any training; deliver schema + fixtures + labels + provenance + results to Weft-Loom #104.

---

## 4. Evidence labels

| Claim | Label |
|---|---|
| 1964→32 vs 2867 reproduction, all A6 table values, same-function control, fork–join κ | `EMPIRICAL_TOY_VERIFIED` (437/437 checks) |
| Radix-$k$ frontier (32→23→20), log-$n$ scaling, unit-transport non-rescue, damping curves | `EMPIRICAL_TOY_VERIFIED` (new, independent) |
| Gauge Pareto map; A2 geometric-gauge κ values (106655/6861/16.66); Theorem 1 on all configs | `EMPIRICAL_TOY_VERIFIED` + `PROVED_EXACT` (bound checked numerically everywhere) |
| 50% paired-$H_{64}$ impulse loss (exact α=1/2, all 128 axes), $H_{128}$/null-code recovery, parity forensics (512/512, multiples of 64, 0/512 input-signed, 0/512 repaired) | `EMPIRICAL_TOY_VERIFIED` |
| $\alpha_{16}=0.681021576136055\ldots$ vs `0.6801f` (gap 0.000921552389564595), pooled MC + direct simulation, null gain +0.001446 | `EMPIRICAL_TOY_VERIFIED` (law re-derived; interval matched to input precision) |
| Synthetic heavy-tailed/outlier-spiked codec comparison | `EMPIRICAL_TOY_VERIFIED` (synthetic blocks only — no claim about real model weights, WEIGHTS=0) |
| CLCI-Bench specification | `ACTIONABLE_UPGRADE` (design with cost + falsification tests; addresses the three HOLD findings) |
| Integration points for kernels/silic0n | `ACTIONABLE_UPGRADE` (line-level, verified against the cached v9 patch/cartridge.py/lattices.py) |

## 5. Reproduction receipt

```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi507
uv run --no-project --with numpy python -B flash_pc_skipdag.py > flash_pc_skipdag.json
uv run --no-project --with numpy python -B flash_e8_codec.py  > flash_e8_codec.json
sha256sum flash_pc_skipdag.py flash_pc_skipdag.json flash_e8_codec.py flash_e8_codec.json M4_FLASH_PC_E8_BAYT43.md
```

**Receipt (2027-01-01, this run):** `flash_pc_skipdag.py` sha256 `9cfe633879b4e98d…24d2d` → `flash_pc_skipdag.json` `4e350fffc2744ebc…49a95` (**437/437 checks pass, 0 bare asserts**); `flash_e8_codec.py` `6ddc0a527a7b6e23…a769fd` → `flash_e8_codec.json` `a1802f1ed94e29ba…12e6a` (**52/52 checks pass, 0 bare asserts**). Full 64-hex digests:

```
9cfe633879b4e98d7f469bda56e6a46e5f2743c3a5896f4ac6c568bc49924d2d  flash_pc_skipdag.py
4e350fffc2744ebc8d95598898c78d397702062ba54f2929634658f983d49a95  flash_pc_skipdag.json
6ddc0a527a7b6e23edfddd7591a9c120953f0c1f17aad408888aba4fa0a769fd  flash_e8_codec.py
a1802f1ed94e29bac39c0d8dc162b3151477d516c03ab4ea666e74da80612e6a  flash_e8_codec.json
```

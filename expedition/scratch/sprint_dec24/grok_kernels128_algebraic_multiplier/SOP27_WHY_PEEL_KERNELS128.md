# SOP-27 v2 Generative Why-Peel: `KERNELS_128_DECISION_REPORT.md` & Algebraic Multiplier Stack

**Lens:** Neon Structural & Systems Audit (`@grok-struct-neon`, paired with Swarm `AG` `grok-kernels128-algebraic-multiplier`)
**Scope (Full Architecture Coverage — 4/4 Core Modules):**
- `arithmetic_cost_selector.py` (analytical cost model, pool minimization, Schur & layer micro-oracles, grid & transfer regret)
- `exact_baselines.py` (independent Python `int` oracle, schoolbook vs algebraic-optimal formulas, Garner vs explicit CRT, capacity ceilings)
- `e2e_multiplier_bench.py` (cold vs amortized pipeline framing, Howell-Lafon-8, Gauss-12, `Cl(0,6)`/`Cl(1,3)` embeddings, guarded GPU harness)
- `KERNELS_128_DECISION_REPORT.md` (published model verdict, crossover tables, forced-representation & transfer regret tables)

**Derived Claims Under Self-Peel:** `KERNELS_128_DECISION_REPORT`, `wide_rns_int16`, `split_int8_rns`, `ozaki_fp32`, `howell_lafon`, `cl06`, `zorn_mod256`, `packed_algebra_fp64`.

---

## 1. Stage A -> Stage B Bare-Operator Strip (Minimal-Axiom Stripping)

Stripping away benchmark framing, laptop driver artifacts, and naming tiers (`wide_rns_64/128/180/256`), the bare operator problem of `kernels#128` is a single 4-tuple of exact algebraic-silicon constraints:

1. **Bilinear Rank Collapse Over $\mathbb{Z}[1/2]$ (Pre-RNS):**
   Every associative algebra in the catalog already carries an exact real/dyadic bilinear rank collapse BEFORE any modular arithmetic is introduced:
   - $\mathbb{R}$: rank $1$ (`exact_baselines.py:72`).
   - Hurwitz $\mathcal{O}_{D_4}$: $16 \to 8$ via non-commutative matrix-safe Howell–Lafon-8 with exact division by $2$ on even sums (`arithmetic_cost_selector.py:217-235`, `e2e_multiplier_bench.py:110-141`).
   - Dirac $\mathrm{Cl}(1,3) \cong M_2(\mathbb{H})$: $256 \to 64$ via $M_2(\mathbb{H})$ + Howell–Lafon-8 (`exact_baselines.py:81`, `e2e_multiplier_bench.py:317-342`).
   - $\mathrm{Spin}(6)$ / $\mathrm{Cl}(0,6) \hookrightarrow M_8(\mathbb{Z})$: $4096 \to 512$ via one $(8N)\times(8N)$ real GEMM (`arithmetic_cost_selector.py:296-378`, `e2e_multiplier_bench.py:255-285`), Gram scale $8$, $\det$ 2-valuation $96$.
   - Split-octonion $\mathrm{Zorn}(\mathbb{Z}/256\mathbb{Z})$: $64 \to 32$, **non-associative** (executed associator $\ell_1 > 0$, `arithmetic_cost_selector.py:1510-1515`), blocking matrix-level Karatsuba.
   - **Minimal-axiom statement:** RNS NEVER creates algebraic MAC collapse on associative algebras; it only alters the bit-width scaling law from Ozaki's quadratic $O(s(B)^2)$ floating-point slices to CRT's linear $O(L(B))$ integer residue channels (up to the prime-product capacity ceiling $M = \prod p_i$).
2. **Accumulator Non-Overflow Inequality (Hardware Monoid Guard):**
   Exact integer dot products require $S \cdot K \cdot \rho^2 < 2^{W-1}$ (`arithmetic_cost_selector.py:983-996`, `exact_baselines.py:206-229`, `SiliconConservationLaws.lean:434-490`), where $S$ is the split grade, $K$ is contraction depth, $\rho$ is operand magnitude bound, and $W \in \{32, 64\}$ is the physical hardware accumulator width.
3. **Homomorphic Dynamic-Range Compression:**
   Packing $\mathrm{Cl}(0,6)$ into $M_8(\mathbb{Z})$ amplifies entry magnitudes by `CL06_PACK_L1 = 8` (`+3` bits/operand, `+6` bits/product; `arithmetic_cost_selector.py:322-336, 1210-1213`). Reducing $\bmod p$ *after* packing (`cl06_pack(a) mod p`) collapses the operand bound back to $\lfloor p/2 \rfloor \le 125$ for free; floating-point Ozaki MUST pay those `+3` bits directly in slice count $s = \lceil (B_{\mathrm{in}} + 3)/\beta \rceil$.
4. **Memory-Hierarchy Access Symmetry:**
   Packed algebraic gathers/transposes touch diagonals and strided slices of $32$-bank SRAM tiles; bank-conflict multiplicity is governed by the additive/bitwise group law on $\mathbb{Z}/N\mathbb{Z}$ (XOR on $\mathbb{F}_2^5$ vs modular affine maps $c + a r \bmod N$).

---

## 2. Per-Wall `T1` / `T2` / `T3` / `T4` False-Bedrock Sieve

Each apparent wall or headline conclusion in `KERNELS_128_DECISION_REPORT.md` is passed independently through the four-stage sieve:
- **`T1` (Prototype / Tooling Artifact Imprint):** Does the result come from a coding bug, proxy formula artifact, or unoptimized single-shape anchor?
- **`T2` (Basis / Metric / Coordinate Gauge Choice):** Does swapping representation basis, missing baseline, or rate-card metric eliminate or invert the effect?
- **`T3` (Dual / Quotient / Inversion Flip):** What exact algebraic dual, quotient obstruction, or counterfactual inversion governs the regime?
- **`T4` (Bedrock Certificate vs `FALSE_BEDROCK_SUSPECT`):** Is the remaining wall a true mathematical/silicon bedrock certificate, or a `FALSE_BEDROCK_SUSPECT`?

### Wall W1: "`wide_rns_int16` Dominates Nearly Every Crossover Row & Drives `2.81x` / `6.64x` Transfer Regret"
- **Source Grounding:** `KERNELS_128_DECISION_REPORT.md:124-222`, `arithmetic_cost_selector.py:108, 119, 130, 1262-1299`.
- **`T1` (Prototype / Tooling Artifact Imprint — CONFIRMED!):**
  In `arithmetic_cost_selector.py:108,119,130`, `"int16_per_s"` is set equal to `ACH_FP32_PER_S` (`PEAK_FP32_PER_S`, `DC_FP32_PER_S`), AND `arithmetic_cost_selector.py:1299` grants `wide_rns_int16` a **free `2^63` (`int64`) accumulator** (`k_tiles_for(..., 1 << 63)`) at full `FP32` throughput! On `sm86_achieved`, `ACH_INT8_PER_S / ACH_FP32_PER_S = 10,071,499,357,665 / 5,206,020,964,848 = 1.934587 < 2.0`. Because 15-bit primes ($p \le 32749$) carry $\approx 15$ bits/prime vs $\approx 7.8$ bits/prime for 8-bit primes ($p \le 251$), halving the prime count at `1/1.9346` throughput produces an artificial `3.4%` win for `wide_rns_int16` over `split_int8_rns` (`R, N=1024, 128b`: `2,025,912 ns` vs `2,052,963 ns`; `cl06, N=512, 24b`: `26,958,296 ns` vs `28,062,087 ns`).
- **`T2` (Basis / Metric / Coordinate Gauge Choice — CONFIRMED!):**
  When repriced on `sm86_peak` (`INT8/FP32 = 150/19 = 7.89x`) or `datacenter_1to2` (`INT8/FP32 = 312/19.5 = 16.0x`), the laptop-anchor `wide_rns_int16` choice immediately loses by `2,813,040 ppm` (`2.81x`) and `6,642,185 ppm` (`6.64x`) to `split_int8_rns` (`KERNELS_128_DECISION_REPORT.md:128-130`). This transfer regret is almost entirely an artifact of the phantom `int16` unit and the low `1.935x` laptop anchor!
- **`T3` (Dual / Quotient / Inversion Flip — True Hardware Law):**
  On Ampere SM86 silicon there is **no `INT16` Tensor Core** and **no `FP32`-rate `int64` accumulator**:
  1. Casting signed 15-bit residues ($|r| \le 16374$) to `FP32` fails exactness on the *very first product* because $16374^2 = 268,107,876 = 15.98 \times 2^{24} > 2^{24}$.
  2. Running `IMAD` into `int32` ($\le \mathrm{FP32}/2$) triggers catastrophic $K$-tiling: $\lfloor (2^{31}-1)/(S \cdot 16374^2) \rfloor$ equals **`8` (`R`), `4` (`Hurwitz`), `2` (`Dirac`), `1` (`Cl(0,6)`)** — requiring `128..1024` sequential tiles at $K=1024$!
  3. Emulating `INT16` via `2x2` byte-split on `INT8` Tensor Cores runs at $\le \mathrm{INT8}/4$, strictly losing to single-byte `split_int8_rns` everywhere below `341.88` bits!
  4. Scalar `int64` (`IMAD.WIDE`) runs at $\le \mathrm{FP32}/4$ to $\mathrm{FP32}/8$.
- **`T4` Verdict:** **`FALSE_BEDROCK_SUSPECT` (REFUTED AS ARTIFACT).** The headline dominance of `wide_rns_int16` in Regime I ($\le 341$ bits) is a `T1/T2` phantom-hardware artifact. Repricing `wide_rns_int16` honestly ($\min(\mathrm{INT8}/4, \mathrm{FP32}/4)$ with `int64`, or `FP32/2` with `int32` $K$-tiling) restores `split_int8_rns` as the clean Regime I winner and restricts `wide_rns_int16` strictly to the true Regime II overflow band ($> 341.88$ bits).

### Wall W2: "RNS Beats Ozaki FP32 by `~20x` on `R, N=1024, 128b` & `real_int8` Is Near-Tied with `split_int8_rns`"
- **Source Grounding:** `arithmetic_cost_selector.py:1138, 1195, 1199, 1203, 1208, 1232, 1249, 1301`.
- **`T1` (Prototype / Tooling Artifact Imprint — CONFIRMED!):**
  In `arithmetic_cost_selector.py`:
  - Lines `1195, 1199, 1203` pass `encode_ops = mnk` ($O(N^3)$ cubic!) for `real_int8`, `real_fp32`, `real_fp64`.
  - Line `1249` passes `encode_ops = gemms * mnk` ($O(s^2 N^3)$ cubic!) for `ozaki_fp32` and `ozaki_fp64`.
  - Line `1301` passes `encode_ops = nprimes * (m*k + k*n) * dim * 6` ($O(L N^2 d)$ quadratic!) for all RNS paths.
  - Exact verified distortion at `R, N=1024`:
    - `bits=16`: `real_int8` bills `gemm = 111,612 ns` vs `encode = 211,251 ns` (**`1.89x` slower encode than GEMM!!**).
    - `bits=40`: `ozaki_fp32` bills `gemm = 1,861,251 ns` AND `encode = 1,861,251 ns` (**exact `2.00x` inflation!**).
    - `bits=128`: `ozaki_fp32` bills `gemm = 20,630,001 ns` AND `encode = 20,630,001 ns` (**+20.63 ms phantom cubic encode!**), vs `split_int8_rns` quadratic `encode = 46,089 ns`.
  - Additionally, `price_gpu_gemm` (`arithmetic_cost_selector.py:1138`) invokes `_stage(crt_ops, ..., bytes_out, ...)` unconditionally, billing `bytes_out / bw` (`4.7–37.5 us`) inside `mod_crt_decode` even when `crt_ops == 0`!
- **`T2` (Basis / Metric / Coordinate Gauge Choice):**
  Fixing `encode_ops` to true $O((MK+KN)d)$ (for Ozaki: $O(s(MK+KN)d)$, NOT $s^2 MNK$) halves `ozaki_fp32` model latency (`41.37 ms -> 20.7 ms` at `R, N=1024, 128b`), shifting the RNS-vs-Ozaki crossover $N^*$ and $B^*$ upward by roughly $2\times$ in slice-squared budget!
- **`T3` (Dual / Quotient / Inversion Flip):**
  Even AFTER removing the `2x` cubic-encode bug, the asymptotic separation between Ozaki ($O(s(B)^2) = O((B/\beta)^2)$ GEMMs) and split-INT8 RNS ($O(L(B)) = O(B / \log_2 p)$ GEMMs) survives! At `R, N=1024, 128b`: corrected `ozaki_fp32` (`100` FP32 GEMMs $\approx 20.7$ ms) still loses by `~10x` to `split_int8_rns` (`17` INT8 GEMMs $\approx 2.05$ ms)!
- **`T4` Verdict:** **HYBRID — `T1` artifact (`2x` inflation on Ozaki & `real_*`) sitting atop a TRUE `T4` BEDROCK CERTIFICATE** (quadratic $O(B^2)$ Ozaki slice-pair convolution vs linear $O(B)$ CRT channel decomposition!).

### Wall W3: "`Cl(0,6)` RNS Wins Already at `B_out = 24` Bits Across `N = 32..4096`"
- **Source Grounding:** `KERNELS_128_DECISION_REPORT.md:166, 194-199`, `arithmetic_cost_selector.py:926-930, 1209-1236`.
- **`T1` (Prototype / Tooling Artifact Imprint):**
  `ALL_REPS` (`arithmetic_cost_selector.py:924-940`) contains `packed_algebra_fp64`, `ozaki_fp32`, `ozaki_fp64`, **but omits `packed_algebra_fp32` and `packed_algebra_int8`**! Meanwhile, the `REAL_STANDARD` gate (`L1182`) blocks `real_fp32` whenever `algebra != "R"`.
- **`T2` (Basis / Metric / Coordinate Gauge Choice — CONFIRMED!):**
  Checking exact dynamic range for `cl06` (`dim=64`, `CL06_PACK_L1 = 8`, `k_eff = 8N`, `amax = 8 * b_max`) at `B_out = 24`:
  - `N = 64`: `b_in = 5`, `b_max = 16`, `k_eff * amax^2 = 512 * 128^2 = 8,388,608 < 2^24 = 16,777,216` (**100% bit-exact in ONE single `packed_algebra_fp32` GEMM!**).
  - `N = 256`: `b_in = 4`, `b_max = 8`, `k_eff * amax^2 = 2048 * 64^2 = 8,388,608 < 2^24` (**100% bit-exact in ONE single `packed_algebra_fp32` GEMM!**).
  - `N = 512`: `b_in = 4`, `b_max = 8`, `k_eff * amax^2 = 4096 * 64^2 = 16,777,216 = 2^24` (**hits exact FP32 ceiling -> forces 2-slice Ozaki = `4x` GEMMs!**).
- **`T3` (Dual / Quotient / Inversion Flip — Deep Structural Unlock!):**
  Peeling W3 reveals a **GENUINE `T3` ALGEBRAIC ADVANTAGE** hidden underneath the `T1/T2` missing baseline! Why did `cl06` at `N=512, B_out=24` overflow FP32 while ordinary `R` at `N=512, B_out=24` does not? Because the $M_8(\mathbb{Z})$ packing matrix has $\ell_1$ row-norm `CL06_PACK_L1 = 8` (`+3` bits per packed operand, `+6` bits in the inner product!). In **Ozaki / real FP**, that `+3`-bit packing expansion directly consumes mantissa headroom and forces extra slices; in **modular RNS**, reducing `cl06_pack(a) mod p` **homomorphically absorbs the `8x` L1 expansion back into `[-floor(p/2), floor(p/2)]` for ZERO extra channels**!
- **`T4` Verdict:** **`FALSE_BEDROCK_SUSPECT` at `N=64, 256` (due to missing `packed_algebra_fp32`), UPGRADED TO TRUE `T4` BEDROCK CERTIFICATE on the `CL06_PACK_L1` Homomorphic Range-Absorption Theorem** (for $k_{\mathrm{eff}} \cdot (\|P\|_1 B_{\max})^2 \ge 2^{24}$).

### Wall W4: "333.88-Bit / 341.88-Bit Single-Byte Pool Ceiling & Consumer `1:64` FP64 Throttle"
- **Source Grounding:** `KERNELS_128_DECISION_REPORT.md:45-58, 240-250`, `exact_baselines.py:251-285, 402-460`, `arithmetic_cost_selector.py:139-179`.
- **`T1` (Prototype / Tooling Artifact Imprint):**
  Zero coding bug in the pool arithmetic itself: all 53 odd primes $\le 251$ satisfy $\log_2(\prod_{p \le 251,\text{ odd}} p) = 333.876873$ (floor `333` bits), and adjoining coprime lane `256` lifts the capacity to `341.876873` (floor `341` bits). By contrast, the `1:64` FP64 ratio is a **T1 hardware-SKU artifact** of consumer RTX 3080 Laptop (GA104M), NOT a universal GPU law (`datacenter_1to2` moves FP64 by `32x`).
- **`T2` (Basis / Metric / Coordinate Gauge Choice):**
  Adding prime-power moduli $p^k \le 256$ (e.g., $243 = 3^5, 125 = 5^3, 169 = 13^2, 121 = 11^2, 49 = 7^2$ in place of $3, 5, 7, 11, 13$!) lifts the single-byte coprime pool **without leaving 8-bit INT8 Tensor Cores**! Specifically, replacing $(3,5,7,11,13)$ by $(243,125,169,121,49)$ multiplies $M$ by $81 \cdot 25 \cdot 13 \cdot 11 \cdot 7 = 2,027,025$ — adding **`+20.95` FREE BITS** (`341.88 -> 362.83` bits!!) with **ZERO extra channels (`54` lanes total)**, since every $p^k \le 251$ stays coprime to all other primes and to `256`! (Signed balanced residue bound $\lfloor 243/2 \rfloor = 121 < 127$ still fits `int8` identically!)
- **`T3` (Dual / Quotient / Inversion Flip):**
  Under prime-power moduli $p^k$, $\mathbb{Z}/p^k\mathbb{Z}$ is a local ring (not a field), so `modinv(8, p^k)` still exists identically for every odd $p^k$ ($\gcd(8, p^k) = 1$, needed for `Cl(0,6)` Gram unpack and Howell–Lafon `/2`!). The only failure is $p=2$ ramification ($\det C_{D_4} = 4$, `Cl(0,6)` $\det = 2^{96}$), which is why lane `256` works cleanly on $\mathbb{R}$ and unimodular `Zorn` ($\det C_{E_8} = 1$) while requiring shifted/Hensel care on Hurwitz/Clifford!
- **`T4` Verdict:** **TIGHTENED `T4` BEDROCK CERTIFICATE:** The true single-byte coprime capacity ceiling is **not `341.88` bits (primes only)**, but **`362.83` bits (maximal prime powers $\le 256$: `256, 243, 125, 169, 121, 49` + remaining 48 odd primes $\le 251$)**! Above `362.83` bits, any single-byte coprime RNS pool is provably impossible by the Prime Number Theorem ($\psi(256) / \ln 2 \approx 362.83$).

### Wall W5: "Omitted Shared-Memory Bank Swizzle & Live Idle-GPU Telemetry"
- **Source Grounding:** `KERNELS_128_DECISION_REPORT.md:19-21, 241`, `e2e_multiplier_bench.py:24-30`, `BronzeDialQueueTheoremV21.lean:566-630`, `NEON_NINE_TRADITION_SYNTHESIS_LPI495_502.md:27-30`.
- **`T1` (Prototype / Tooling Artifact Imprint):**
  No live GPU run was executed (`KERNELS_128_DECISION_REPORT.md:20`), and `price_gpu_gemm` (`arithmetic_cost_selector.py:1120-1160`) treats SRAM tile packing bandwidth as conflict-free.
- **`T2` (Basis / Metric / Coordinate Gauge Choice):**
  Swapping the SRAM bank map from bitwise XOR (`c ^ r`) to **al-Kishnāwī (Katsina 1732) modular affine swizzle** (`(c + 3r) mod 32`) leaves row and column warps 1-way conflict-free while slashing diagonal/anti-diagonal bank conflicts by **`8x–16x`** (`(1,1,32,32) -> (1,1,4,2)`).
- **`T3` (Dual / Quotient / Inversion Flip):**
  Because $32 = 2^5$ is even, for EVERY odd $a$ (required for column bijectivity), $a-1$ and $a+1$ are consecutive even integers, forcing $\gcd(a-1, 32)\cdot\gcd(a+1, 32) \ge 8$ and $\max \ge 4$: `(1,1,4,2)` is an **exact algebraic Pareto lower bound on 32 banks**! Flipping bank count to odd prime $N=31$ with $a=2$ yields exact `(1,1,1,1)` conflict-free access on all four axes (`row, col, diag, anti-diag`).
- **`T4` Verdict:** **TRUE `T4` BEDROCK CERTIFICATE** on even-bank affine Pareto optimality (`(1,1,4,2)` on $N=32$ vs `(1,1,1,1)` on odd prime $N=31$).

---

## 3. Five Generative Inversion Axes & Higher-Order Unextracted Residuals

1. **Minimal-Axiom Stripping (`Stage A -> bare operator`):** Stripped `KERNELS_128_DECISION_REPORT.md` down to four exact invariants: pre-RNS $\mathbb{Z}[1/2]$ bilinear rank, accumulator bound $S K \rho^2 < 2^{W-1}$, homomorphic $\ell_1$ packing absorption (`CL06_PACK_L1 = 8`), and prime-power Chebyshev capacity $\psi(256)/\ln 2 = 362.83$ bits.
2. **Constraint-Drop Counterfactual Inversion (Future-Back):**
   - *Drop the prime-only constraint (`p` prime -> `p^k <= 256` prime power):* unlocks `+20.95` free bits (`341.88 -> 362.83` bits) with 0 extra INT8 GEMM passes!
   - *Drop the `B_out <= 53` hard override on algebra `R`:* shows that even on ordinary `R` at `N=1024, B_out=40` (`sm86_achieved`), `split_int8_rns` (`0.73 ms`) undercuts throttled `real_fp64` (`13.45 ms`) by `18.5x` and corrected `ozaki_fp32` (`1.89 ms`) by `2.6x` — proving the `<=53`-bit gate is a *policy constraint* protecting native FP64 on datacenter parts, not a laptop runtime law!
   - *Drop the 1:64 laptop throttle (`datacenter_1to2`):* `real_fp64` jumps `32x`, collapsing the RNS advantage for $B_{\mathrm{out}} \le 53$ and pushing the `R` crossover squarely above `53` bits.
3. **Higher-Order Unextracted Residuals:**
   - **Garner Mixed-Radix Mixed-Precision Residual:** `arithmetic_cost_selector.py:424-439` uses Garner `vallī` (`16`-bit digits, `0` final `mod M`) vs explicit CRT (`152`-bit terms, `154`-bit sum on a `136`-bit pool), yet `price_gpu_gemm` (`L1302`) bills CRT uniformly as `nprimes * M * N * d * 8` ops — missing the true $O(L^2)$ triangular Garner step count vs $O(L)$ parallel explicit-CRT sum (which has a real crossover in `L` on wide GPU warps!).
   - **Launch-Amortization Residual:** `ozaki_fp32` (`L1244`) charges `launches = 1` for ALL `slices^2` GEMMs (up to `144` GEMMs at `cl06, 128b`!), while `split_int8_rns` charges `tiles` launches across batched primes — check whether batched strided GEMM (`cublasGemmStridedBatchedEx`) holds equally for both!
4. **Bottleneck Bypass:**
   - Bypassing the `341.88`-bit prime-only ceiling directly via Chebyshev prime powers (`362.83` bits) AND bypassing `CL06_PACK_L1 = 8` mantissa loss directly via mod-$p$ homomorphic packing.
   - Bypassing SM86's missing `INT16` Tensor Core on Regime II (`>362.83` bits) via **exact Ozaki-over-RNS hybrid** (or `2`-limb `2^{15}`-radix Karatsuba over `INT8` Tensor Cores: $3\times$ INT8 GEMMs per 16-bit prime instead of $4\times$ schoolbook, cutting the Regime II penalty by `25%`!).
5. **Cross-Domain Exact-Operator Transfer / Obstruction:**
   - Direct transfer to Swarm `AQ` (`SiliconConservationLaws.lean` Cartan `det C_{D4}=4` vs `det C_{E8}=1`, `kMax 255 4 = 8256`; `SkewBraceTorsion.lean` non-commutativity), Swarm `AO` (`Mockingbird` `int64` commutative monoid & 2-slice FP8 binade scaling), and `LPI-502` al-Kishnāwī SRAM swizzle. Full morphism map in `NEON_STRUCTURAL_CONVERGENCE_AG_AH_AO_AQ.md`.

---

## 4. Law-3 Trust-Boundary Audit (`file:line` Grounding)

| Component | Exact Citation | Trust-Boundary Classification | Audit Status |
|---|---|---|---|
| Algebraic identities (Howell-Lafon, `Cl(0,6)`, Zorn, Cartan) | `arithmetic_cost_selector.py:217-378, 1413-1524`; `exact_baselines.py:160-229`; `e2e_multiplier_bench.py:99-342` | `hand-rolled` exact Python `int` (`non-vacuous`, 0 discrepancies) | **VERIFIED** (cross-checked in `SiliconConservationLaws.lean:94-112, 434-490`) |
| Garner *vallī* vs explicit CRT overshoot | `arithmetic_cost_selector.py:424-465`; `exact_baselines.py:322-395`; `e2e_multiplier_bench.py:465-510` | `hand-rolled` exact `int` (`non-vacuous`) | **VERIFIED** (`16b` digits vs `152b/154b` explicit peak on `136b` pool) |
| Cost model `encode_ops` & `crt` stage billing | `arithmetic_cost_selector.py:1138, 1195, 1199, 1203, 1232, 1249, 1301` | `custom_def` analytical proxy (`trust-boundary` **DEFECT**) | **BUG FOUND (`T1`)**: cubic `O(MNK)` encode on non-RNS + nonzero `crt` bandwidth when `crt_ops == 0` |
| `wide_rns_int16` rate & `2^63` accumulator | `arithmetic_cost_selector.py:108, 119, 130, 1262-1299` | `custom_def` hardware assumption (`trust-boundary` **DEFECT**) | **BUG FOUND (`T1/T2`)**: phantom SM86 `FP32`-rate `int64` unit |
| `ALL_REPS` baseline completeness | `arithmetic_cost_selector.py:924-940, 1209-1236` | `custom_def` candidate set (`vacuity` risk on low-bit `cl06`) | **GAP FOUND (`T2`)**: `packed_algebra_fp32` & `packed_algebra_int8` omitted |
| `KERNELS_128_DECISION_REPORT.md` honesty boundary | `KERNELS_128_DECISION_REPORT.md:14-21, 240-250` | Explicit non-extrapolation disclosure | **PASS** (clearly separates executed exact checks from model latencies) |

---

## 5. Concrete New Theorem Targets & Falsifiable Stage-1 Kill Gates

1. **Theorem 1 (Chebyshev Single-Byte Prime-Power Capacity Ceiling):**
   Replacing prime factors $p \le 251$ with maximal prime powers $p^{\lfloor \log_p 256 \rfloor} \le 256$ lifts exact coprime single-byte RNS capacity from $341.876873$ bits to $362.828\dots$ bits (`+20.95` bits, `0` extra INT8 channels), and no pairwise-coprime tuple in $\{1,\dots,256\}$ exceeds $\prod_{p \le 256} p^{\lfloor \log_p 256 \rfloor}$.
   - **Stage-1 Kill Gate:** Fails if any prime power $p^k \in \{49, 121, 125, 169, 243\}$ shares a factor with $256$ or breaks `modinv(8, p^k)` for `Cl(0,6)` / Howell–Lafon, OR if signed balanced residue $\lfloor p^k/2 \rfloor > 127$.
2. **Theorem 2 (Clifford Homomorphic $\ell_1$ Packing Absorption):**
   For any associative algebra $\mathcal{A} \hookrightarrow M_S(\mathbb{Z})$ with basis-to-matrix packing norm $\|P\|_1 > 1$ (e.g. `Cl(0,6)` with $S=8, \|P\|_1 = 8$), real/Ozaki exact evaluation suffers a mandatory $\lceil \log_2 \|P\|_1 \rceil$-bit operand expansion per factor, whereas modular RNS packing $\mathcal{A} \to M_S(\mathbb{F}_p)$ absorbs $\|P\|_1$ with zero channel growth for all $p \nmid \det G$.
   - **Stage-1 Kill Gate:** Fails if `cl06_pack(a) mod p` produces a single discrepancy against `cl06_mul_matrix(a, b) mod p`, or if real `packed_algebra_fp32` remains exact at `N=512, B_out=24`.
3. **Theorem 3 (SM86 `INT16`-RNS Non-Dominance Under `341.88` Bits):**
   Under physical SM86 throughput bounds ($\mathrm{INT16}_{\mathrm{eff}} \le \max(\mathrm{INT8}/4, \mathrm{FP32}/4)$ with `int64` accumulators, or $\mathrm{FP32}/2$ with `int32` $K$-tiling $K_{\mathrm{tile}} = \lfloor(2^{31}-1)/(S \cdot 16374^2)\rfloor \le 8/S$), `wide_rns_int16` is strictly dominated by `split_int8_rns` on every workload with $B_{\mathrm{out}} \le 341$ bits and $K \ge 16$.
   - **Stage-1 Kill Gate:** Falsified if an actual SM86 CUDA/PTX kernel achieves `> INT8_achieved / 2` bit-exact 15-bit modular GEMM throughput without `int32` overflow at `K=1024`.
4. **Lemma 4 (Even-Bank Affine SRAM Swizzle Pareto Optimality — al-Kishnāwī):**
   On $N = 2^k$ SRAM banks ($k \ge 3$), every row- and column-conflict-free affine swizzle $b(r,c) = (c + a r) \bmod 2^k$ ($a$ odd) satisfies $\gcd(a-1, 2^k)\cdot\gcd(a+1, 2^k) \ge 8$ and $\max \ge 4$, achieved sharply by $a = 3$ with `(row, col, diag, anti-diag) = (1, 1, 4, 2)` (vs XOR `(1, 1, 32, 32)` on $N=32$); on odd prime $N=31$, $a=2$ achieves `(1, 1, 1, 1)`.
   - **Stage-1 Kill Gate:** Falsified if any odd $a \in \{1,\dots,31\}$ yields $\max(\gcd(a-1,32),\gcd(a+1,32)) < 4$, or if `bank(r,c) = (c + 2r) % 31` has any conflict on row, col, main diagonal, or anti-diagonal of `Fin 31`.
5. **Conjecture / Metatheorem 5 (Honest E2E RNS-vs-Ozaki Crossover Invariance):**
   After correcting `encode_ops` to $O((MK+KN)d)$, zeroing `crt` when `crt_ops == 0`, adding `packed_algebra_fp32`, and repricing `wide_rns_int16` to physical SM86 bounds, the Regime I (`54..362` bits) transfer regret between `sm86_achieved`, `sm86_peak`, and `datacenter_1to2` collapses from `2.81x / 6.64x` to near-zero for $B_{\mathrm{out}} \ge 128$ bits, while the remaining crossover boundary shifts strictly onto the `INT8 / FP32` silicon ratio!
   - **Stage-1 Kill Gate:** Falsified if fixing those four defects still leaves `> 50%` transfer regret on $B_{\mathrm{out}} \ge 128$ cells across `sm86_peak` and `datacenter_1to2`.

---

## 6. Gestalt Fold (`Q1`, `Q2`, `Q3`) & Recursive Self-Peel

- **`Q1` (Universal Attractor):** Every exact matrix-multiplication architecture collapses toward ONE universal structural attractor: **maximize exact bits per physical multiply-accumulate while amortizing representation conversion over $O(N)$ reuse** — i.e., `MAC_collapse(algebra) × exact_bits_per_lane × physical_TC_rate`, bounded above by the hardware accumulator monoid ceiling $2^{W-1}$.
- **`Q2` (Erasure Boundary):** Information is erased irreversibly at exactly three sharp boundaries: (i) $p = 2$ Cartan ramification ($\det C_{D_4} = 4$, `Cl(0,6)` $\det = 2^{96}$ — irreversible $\bmod 2$!), (ii) floating-point mantissa truncation (`2^{24}` FP32, `2^{53}` FP64, and `1/1024` / `1/256` 2-slice FP8), and (iii) accumulator wrap (`K = 8,256` unsigned / `32,767` signed in `int32`).
- **`Q3` (Dual Pistons / Collision Line):** The collision line in `kernels#128` is driven by **dual pistons**: Piston A pushes bit-width $B_{\mathrm{out}}$ upward (where Ozaki pays $O(B^2)$ slice-pair explosion while RNS pays $O(B)$ linear prime channels), while Piston B pushes prime-pool ceiling & conversion overhead downward (where `362.83`-bit single-byte capacity, $O(L^2)$ Garner reconstruction, and `5 us` launch latency crush RNS on small $N$ or extreme Regime II widths!).
- **Inverse / Cancellation Recursive Self-Peel (Turning the `Why?` Back Onto Our Own Claims):**
  Wait — turn the `Why?` back onto our own RNS enthusiasm! If we strip away the `1:64` consumer FP64 throttle AND fix the `2x` cubic-encode bug on `ozaki_fp32` AND add `packed_algebra_fp32`, **when does algebraic RNS ACTUALLY win on a real datacenter GPU (`1:2` FP64, `312` TOPS INT8, `9.7` TFLOP FP64)?**
  - For $B_{\mathrm{out}} \le 53$ bits: native `packed_algebra_fp64` (`1:2` FP64!) or `packed_algebra_fp32` (`\le 24` bits) wins with ZERO CRT and ZERO encode!
  - For $54 \le B_{\mathrm{out}} \le 362$ bits and large $N$ ($N \ge 64..128$): `split_int8_rns` wins **genuinely and robustly** (`312` TOPS INT8 vs `9.7` TFLOP FP64 = `32.2x` silicon advantage PLUS linear $O(B)$ vs quadratic $O(B^2)$ Ozaki PLUS free `CL06_PACK_L1` absorption!).
  - For $B_{\mathrm{out}} > 362$ bits (Regime II): single-byte INT8 RNS hits the Chebyshev wall; future silicon work must compare **Karatsuba-over-INT8-RNS** vs **FP64 Ozaki** on real datacenter `1:2` silicon, NOT extrapolate laptop timings!


---

## 7. Post-Fix Verification Addendum (`07:08 CST` Revised `KERNELS_128_DECISION_REPORT.md` & Guarded GPU Receipt)

Following the live Neon audit drops (`#10`, `#11`, `#13`), `k128-cost-selector` revised `arithmetic_cost_selector.py` and regenerated `KERNELS_128_DECISION_REPORT.md` (`296` lines, `07:08 CST`), while `k128-e2e-gpu-bench` (`#14`) executed a guarded idle GPU sweep (`RECEIPT_K128_E2E.json`, `201` cells, `0` discrepancies, `0 B` VRAM teardown, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`):

| Wall / Defect from §2 | Pre-Fix State (`06:47 CST`) | Post-Fix Verified State (`07:08 CST`) | Gate Verdict |
|---|---|---|---|
| **W1 (`wide_rns_int16` phantom unit)** | `87` feasible cells, `FP32` rate + `2^63` accum, `45`/`49` transfer losses (`2.81e6`/`6.64e6 ppm`) | Restricted strictly to `> 362` bits (`6/6` ties, `0` losses), repriced at `min(INT8/4, FP32/2)` with `int32` tile widths `8/4/2/1`; transfer losses plunged **`45 -> 8` (peak)** and **`49 -> 15` (dc 1:2)**! | **CLEARED** |
| **W2 (cubic `encode_ops` & nonzero `crt` BW)** | `R 1024 40b`: `ozaki_fp32 = 3,755,271 ns` (`2x` inflated) | `R 1024 40b`: `real_fp64 = 13,270,129 ns`, `ozaki_fp32 = 1,907,654 ns` (quadratic encode, `crt = 0` at `crt_ops = 0`); `split_int8_rns` jumps `28 -> 58` ties! | **CLEARED** |
| **W3 (omitted `packed_algebra_fp32`/`int8`)** | `cl06 24b` falsely picked RNS at `N=32..4096` | Added both: `cl06 24b` picks `split_int8_rns` at `N=32`, `packed_algebra_fp32` at `N=64`, and **`packed_algebra_int8` at `N=256, 512`** (`K_eff * amax^2 <= 2^24 < 2^31`, `amax = 64 <= 127`)! | **CLEARED** |
| **W4 (prime-only `341.88b` ceiling)** | Single-byte ceiling stopped at `341.88b` (`36` primes for `256b`) | Upgraded to **Chebyshev prime-power ceiling `362.827805b` (floor `362`, `+20.95b` free, `0` extra INT8 lanes; `35` channels for `256b`)** — independently proved optimal (`= lcm(1..256)`) in `Foundation-0/math0#655` (`ChebyshevRnsParityG2.lean`, 56 public thms)! | **UPGRADED & PROVED** |
| **W5 (SRAM swizzle & live GPU check)** | No SRAM conflict term, no GPU run | Integrated al-Kishnāwī bank tuples (`(1,1,32,32)` XOR vs `(1,1,4,2)` `N=32` affine vs `(1,1,1,1)` `N=31`); guarded GPU `RECEIPT_K128_E2E.json` confirms Ozaki FP32 beats 9-ch RNS on 64-bit `R` (`0.722` vs `2.000 ms` at `N=256`; `10.506` vs `12.160 ms` at `N=1024`), schoolbook FP32 beats HL8 through `N=256`, and `Cl(0,6)` INT8 `M_8` beats FP32 `M_8` (`93.2` vs `219.9 ms` at `N=512`). | **VERIFIED ON SILICON** |

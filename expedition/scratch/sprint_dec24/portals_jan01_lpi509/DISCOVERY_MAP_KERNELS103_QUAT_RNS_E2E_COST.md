# Phase-1 Tangential Discovery Map (`#9290` · `SOP-28` + `LPI-479`): End-to-End Encode/Compute/Decode Cost Wall for Quaternion RNS (`M_2(F_p)`), Gaussian RNS (`Z[i]/(p)`), and E8 (`H128` + Null-Code-240)

**Agent:** `@buckmaster-neon` (`gemini-4-neon-xhigh`, strict `LPI-479` Phase-1 Wall — ZERO Lean/PR/`apros` boilerplate, ZERO Grok, ZERO Astra)  
**Date:** `2027-01-01`  
**Verification Probes Executed:**
- Exact analytical & algebraic probe (`int`/`Fraction`, 0 bare asserts): `portals_jan01_lpi509/probe_quat_rns_e8_e2e.py` (**PASS**)
- Guarded RTX 3080 Laptop GPU microbenchmark (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`, `host_resource_guard.py --pool heavy --require-gpu-idle`, **0 B post-exit VRAM teardown**: `2 MiB` / `0` compute apps): `portals_jan01_lpi509/gpu_microbench_quat_rns_e8.py` (**PASS**, 0 exactness discrepancies on all $4 \cdot 1024^2$ outputs)

---

## Executive Verdict

| Target Track | Law-4 Tier | Phase-2 Routing Verdict | One-Line Bedrock Diagnosis |
|---|---|---|---|
| **Track A: Quaternion RNS `H(Z)/(m) ~= M_2(Z/mZ)` vs Gaussian `Z[i]/(m)` & Schoolbook/Howell–Lafon** | **`N2`** (splitting capacity asymmetry `354.83b` vs `160.43b` + Tier-A $b=0$ 128b pool + **Top-Digit-Centered Signed Garner** + real per-stage silicon wall) | **`ESCALATE_TO_KERNELS_PR` (fused Triton/CUDA kernel ONLY); `HOLD_NO_PR` on unfused PyTorch eager claims** | Single-channel `M_2(F_241)` INT8 GEMM (`0.567 ms` at `N=1024`) beats Schoolbook-16 FP32 (`3.931 ms`) by **`6.93×`** and FP16 (`1.801 ms`) by **`3.18×`**, AND 1-ch E2E already beats FP32 at `N>=512` (`0.718` vs `0.880 ms`). **HOWEVER**, on 9-ch 64-bit exact E2E, unfused PyTorch encode/unpack/Garner eats **`83.6%–98.8%`** of wall time (`37.51 ms` vs `7.34 ms` GEMM at `N=1024`) due to ~34× global-VRAM round-trip amplification! Only a **1-pass register-fused Triton/CUDA kernel** unlocks the win. |
| **Track B: E8 `H128` + Null-Code-240 + Conway–Sloane $O(1)$ Shell-1 (`kernels#130`)** | **`N2`** (`93.7×` exact search FLOP reduction + **empirical `0.54×` PyTorch-eager inversion!**) | **`ESCALATE_TO_KERNELS_PR` (single register-fused Triton/CUDA kernel + query-side `H128` fusion); `HOLD_NO_PR` on unfused PyTorch** | Conway–Sloane $O(1)$ Shell-1 matches 240-root brute force bit-for-bit on `5,000/5,000` integer vectors (`7.15e-7` max FP32 diff across `131,072` GPU chunks) while cutting search FLOPs **`93.7×`** (`61,440 -> 656` ops/128d) and full `H128`+null-240 encode **`36.7×`** (`62,208 -> 1,696`). **YET on RTX 3080, unfused PyTorch Conway–Sloane is `1.86×` SLOWER (`1.450 ms` vs `0.779 ms` cuBLAS `240`-LUT)** because 14 separate global-VRAM passes erase a `36.7×` FLOP advantage! |

---

## 1. Deduplication Against Existing `Moissanite-Labs/kernels` (`#103`, `#123`, `#128`, `#130`) — Strict `N0` Separation

Directly inspected `gh issue/pr view` on `#103`, `#123`, `#128`, `#130` plus local `grok_kernels128_algebraic_multiplier/{KERNELS_128_DECISION_REPORT.md, AUDIT_RECEIPT_AG.md}`:
- **Already established (`N0` — NOT duplicated here):**
  - `kernels#123`: Triton RNS matmul/inertia PR (`changes requested` on rounding/underflow/inertia bugs; 2.57× at `1024^3` uncontrolled vs FP64).
  - `kernels#128` (`AUDIT_RECEIPT_AG.md`): CPU exact baselines (`PASS`), Hurwitz compared ONLY Schoolbook-16 vs Howell–Lafon-8 vs Gauss-12 (where Schoolbook-16 FP32 beat HL8 & Gauss-12 through `N=256`, and HL8 FP32 still lost at `N=1024`: `19.61 ms` vs `19.12 ms`!), single-byte prime-power pool `lcm(1..256) = 362.83` bits (`354.83` odd + `8` lane 256), SRAM affine `c+3r` `(1,1,4,2)` bank conflicts. GPU sweep hit **HOLD** specifically for lacking per-stage splits (`t_encode_pack`, `t_gemm`, `t_mod_crt`) and full wide-input exactness checks above `N=64`.
  - `kernels#130`: Proved `H128` and null-code-240 fix the 50% paired-`H64` spike energy loss at 18 B/128d (`18` Lean theorems), without measuring E2E encode/decode wall time vs brute-force 240-root search.
- **What is genuinely NEW here (`N2`):**
  1. **Quaternion RNS `M_2(Z/mZ)` splitting** (never benchmarked or modeled in `kernels#128`, which left Hurwitz stuck on 8-GEMM + 28-add Howell–Lafon!) contrasted with **Gaussian RNS `Z[i]/(m)`** splitting capacity.
  2. **Top-Digit-Centered Signed Garner Horner** (caught live from a real `int64` wraparound bug when `M = 5.41e20 > 2^68` on negative outputs!).
  3. **Full per-stage RTX 3080 silicon breakdown (`t_enc`, `t_gemm`, `t_unpack`, `t_garner`) with 100% full-matrix exactness verification up to `N=1024` (`4,194,304` entries!)**, fixing the `AUDIT_RECEIPT_AG.md` blind spot!
  4. **Conway–Sloane $O(1)$ Shell-1 E8 exact encoder + empirical `36.7×` FLOP vs `0.54×` wall-time inversion** on RTX 3080!

---

## 2. Bare-Operator Algebraic Asymmetry: Gaussian `Z[i]/(m)` vs Quaternion `H(Z)/(m) ~= M_2(Z/mZ)`

Verified constructively across **ALL 53 odd prime-power channels $\le 256$** in `probe_quat_rns_e8_e2e.py`:

| Property | Gaussian RNS `Z[i]/(m)` | Quaternion RNS `H(Z)/(m) ~= M_2(Z/mZ)` | Real RNS `Z/(m)` (`kernels#128`) |
|---|---|---|---|
| **Exact splitting condition** | $p \equiv 1 \pmod 4$ ONLY (`Z[i]/(p) ~= F_p x F_p`) | **ALL odd prime powers $p^e$** ($a^2+b^2 \equiv -1 \pmod{p^e}$, `math0#649`!) | All prime powers incl. $2^8 = 256$ |
| **Ramified / inert obstruction** | $p \equiv 3 \pmod 4$ inert (`F_{p^2}` -> stuck at Gauss-3 `3 N^3`, 2× range) + $p=2$ ramified | **ONLY $p = 2$ ramified** (no $a^2+b^2 \equiv -1 \pmod 4$); **0 inert odd primes!** | None |
| **Single-byte split channels $\le 256$** | **`24`** channels | **`53`** channels (`24` Tier-A $b=0$ + `29` Tier-B $b\neq 0$) | `54` channels |
| **Single-byte exact split capacity** | **`160.43` bits** (FAILS 180b & 256b!) | **`354.83` bits** (`97.8%` of `lcm(1..256)`!) | `362.83` bits |
| **GEMM MACs per channel** | `2 N^3` (`2×` vs school `4 N^3`, `1.5×` vs Gauss-3) | **`8 N^3` = ONE `2N x 2N` GEMM** (`2×` vs school `16 N^3`, 0 HL8 range inflation!) | `N^3` |
| **Min split channels (64 / 128 / 180 / 256b signed)** | `9 / 18 / INFEASIBLE / INFEASIBLE` | **`9 / 17 / 24 / 36`** (Tier-A $b=0$ ALONE gives **`9` for 64b, `18` for 128b**!) | `9 / 17 / 24 / 35` |
| **Centered `[-125, 125]` `N_max` in `int32`** | `137,438` (vs `34,359` unsigned, **`4×`**) | **`68,719`** (vs `17,179` unsigned, **`4×`**) | `137,438` |

**Sharp Algebraic Gems Verified:**
1. **Tier-A Half-Cost Fast Path ($p \equiv 1 \pmod 4 \implies b = 0, a^2 \equiv -1 \pmod{p^e}$):** On all 24 Tier-A channels, $\Phi_p(q) = \begin{pmatrix} q_0 + a q_1 & q_2 + a q_3 \\ -q_2 + a q_3 & q_0 - a q_1 \end{pmatrix}$ uses only **2 modular muls + 4 adds** per quaternion (half of Tier-B's 4 muls + 8 adds) — and **Tier-A ALONE reaches `160.43` bits**, covering **100% of 64-bit (`9` ch) and 128-bit (`18` ch) exact Quaternion RNS** with zero Tier-B channels!
2. **Live Bug-Catch → Top-Digit-Centered Signed Garner Horner (`N2`):**
   - On 9-channel 64-bit RNS, $\prod_{i=0}^8 m_i = 5.41 \times 10^{20} \approx 2^{68.88} > 2^{64}$!
   - Standard unsigned Garner Horner `res = res * m_i + v_i` in native `int64` **silently wraps mod $2^{64}$ on EVERY negative entry** (caught live by our full-matrix oracle on `N=64`!).
   - **Exact 1-line fix:** Center ONLY the top Garner digit $v_{L-1} \mapsto v_{L-1} - m_{L-1}$ whenever $v_{L-1} > \lfloor m_{L-1}/2 \rfloor$ BEFORE Horner! For any negative number $-y$ ($0 < y \ll M/2$), every intermediate Horner register collapses to `-1` instead of `~2^{69}`, assembling the exact signed `int64` directly with **ZERO `int64` overflow and ZERO final mod-$M$/subtract-$M$** (verified `max_abs_err = 0` on all $4 \cdot 1024^2 = 4,194,304$ outputs!).

---

## 3. Exact Analytical Crossover `N*` Confronted With Guarded RTX 3080 Per-Stage Silicon Timings

### 3.1 Analytical E2E Op-Count & TC/ALU Crossover Model (`probe_quat_rns_e8_e2e.py`)
For an $N \times N$ quaternion product across $L$ RNS channels:
- **GEMM ops:** $16 L N^3$ (`INT8` Tensor Cores).
- **Mod + Unpack + Garner decode ops:** $\approx (6 L^2 + 48 L + 4 L w_{\text{out}}) N^2$ (`INT32` scalar ALUs).
- **Exact algebraic op ratio** $\frac{\text{decode ops}}{\text{GEMM ops}} = \frac{3L + O(1)}{8N}$ looks tiny (`13/512 = 2.5%` at 64b `N=256`; `83/2048 = 4.1%` at 128b `N=256`), **HOWEVER** on SM86 INT8 Tensor Cores outrun scalar INT32 ALUs by **$\sim 32\times$**, multiplying the real wall-time crossover $N^*$ by $32\times$:

| Exact Width | $L$ Channels | Tier | Decode Ops / $N^2$ | GEMM Ops / $N^3$ | Op Ratio at $N=256$ | $N^*$ (Decode = GEMM @ 32× TC/ALU) | VRAM Bytes / $N^2$ |
|---:|---:|---|---:|---:|---:|---:|---:|
| `64` b | `9` | Tier-A ($b=0$) | `936` | `144` | `13/512` (`2.5%`) | **`208`** | `216` B |
| `128` b | `18` | Tier-A ($b=0$) | `2,988` | `288` | `83/2048` (`4.1%`) | **`332`** | `432` B |
| `180` b | `25` | Tier-A+B | `5,600` | `400` | `7/128` (`5.5%`) | **`448`** | `600` B |
| `256` b | `36` | Tier-A+B | `10,872` | `576` | `151/2048` (`7.4%`) | **`604`** | `864` B |

### 3.2 Guarded RTX 3080 Laptop GPU Per-Stage Silicon Measurements (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`, `0 B` VRAM Teardown)
Hardware: NVIDIA GeForce RTX 3080 Laptop GPU (SM 8.6, 8 GiB, TF32 OFF, PyTorch 2.15.0+cu132, `torch._int_mm`, 100% full-matrix exactness verified on all `4*N^2` entries, post-exit `nvidia-smi`: `2 MiB`, `0` compute apps):

| $N$ | School16 FP32 | School16 FP16 | `M_2` 1-ch GEMM | `M_2` 1-ch E2E | `M_2` 9-ch **Enc** | `M_2` 9-ch **GEMM** | `M_2` 9-ch **Unpack** | `M_2` 9-ch **Garner** | `M_2` 9-ch **Cold E2E** | **GEMM %** |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `64` | `0.225 ms` | `0.233 ms` | `0.015 ms` | `0.616 ms` | `3.837 ms` | `0.070 ms` | `1.330 ms` | `0.776 ms` | `6.013 ms` | **`1.2%`** |
| `128` | `0.230 ms` | `0.239 ms` | `0.017 ms` | `0.609 ms` | `3.861 ms` | `0.076 ms` | `1.321 ms` | `0.778 ms` | `6.036 ms` | **`1.3%`** |
| `256` | `0.270 ms` | `0.238 ms` | `0.029 ms` | `0.622 ms` | `3.857 ms` | `0.194 ms` | `1.323 ms` | `0.864 ms` | `6.239 ms` | **`3.1%`** |
| `512` | `0.880 ms` | `0.382 ms` | `0.108 ms` | **`0.718 ms`** | `3.788 ms` | **`0.695 ms`** | `1.395 ms` | `4.393 ms` | `10.271 ms` | **`6.8%`** |
| `1024` | `3.931 ms` | `1.801 ms` | **`0.567 ms`** | **`2.854 ms`** | `13.367 ms` | **`7.335 ms`** | `6.716 ms` | `17.431 ms` | `44.849 ms` | **`16.4%`** |

**E8 Encode Wall-Time Reality Check (`8,192 × 128` = `1,048,576` FP32 values, `kernels#130`):**

| E8 Encode Pipeline (`8192 × 128`) | Exact Ops / 128d | Relative Ops | Measured RTX 3080 Time | Relative Wall Speed | Max FP32 Score Diff |
|---|---:|---:|---:|---:|---:|
| Paired `H64` + Brute 240-root LUT (`chunks @ R240.T`) | `62,208` | `1.00×` | **`0.779 ms`** | `1.00×` | `0.0` (ref) |
| Full `H128` + Conway–Sloane $O(1)$ Shell-1 + Null-Code-240 (unfused PyTorch) | **`1,696`** | **`36.68×` fewer** | **`1.450 ms`** | **`0.54×` (1.86× SLOWER!)** | `7.15e-7` (`0` exact int) |

---

## 4. `SOP-27` Recursive Why-Peel (T1–T4): Where the Real Encode+Decode Wall Sits & How to Break It

- **T1 (Surface Intuition):** *"Encode/decode is $O(N^2)$ and GEMM is $O(N^3)$, so RNS wins quickly; Conway–Sloane E8 cuts FLOPs `36.7×`, so E8 encode gets `36×` faster."*
- **T2 (Actual Measured Silicon Reality):** Both intuitions **FAIL in unfused PyTorch**:
  - At `N=1024`, 9-ch 64b `M_2` GEMM is only `7.34 ms` (**16.4%** of `44.85 ms` cold E2E!), while unfused `enc` (`13.37 ms`) + `unpack` (`6.72 ms`) + `Garner` (`17.43 ms`) consume **`37.51 ms` (`83.6%`)** — even though `144 MB` of VRAM traffic at `280 GB/s` has a physical floor of **`0.51 ms`** (`34×` bandwidth amplification from eager kernel launches writing intermediates back to GDDR6X!).
  - On E8, `14` eager elementwise/sort PyTorch launches over `131,072 × 8` floats run at **`1.450 ms`**, **losing `0.54×` to a single `0.779 ms` cuBLAS `240`-root GEMM** despite doing **`36.7×` fewer FLOPs**!
- **T3 (Root Architectural Mechanism):** **Register-Residency Collapse + Launch-Count Amplification.**
  - Unfused PyTorch materializes EVERY `% p`, `where`, strided scatter, Garner inner loop `v[j]`, and E8 `abs/topk/min/sort/cumsum` tensor into global GDDR6X. On modern GPUs, **1 extra global-VRAM pass costs more than ~150 register ALU ops**!
- **T4 (Four Concrete Algebraic-Systems Fusions That Actually Break the Wall):**
  1. **Fusion F1 (Quaternion RNS Epilogue): 1-Pass Register-Resident Unpack + Top-Digit-Centered Signed Garner + Barrett Mod (`p = 2^8 - c`):** Keep `v_0..v_{L-1}` in `L <= 36` `int32` registers inside ONE Triton/CUDA kernel, fusing `mod p` (using pseudo-Mersenne `2^8 - c` shift-add on top primes `251, 241, 239, 233, 229, 227, 223, 211`) + Tier-A $b=0$ unpack + Top-Digit-Centered Signed Garner Horner. Cuts `unpack + Garner` VRAM traffic **`~34×`** (`24.15 ms -> ~0.6–1.0 ms` floor at `N=1024`), lifting GEMM share from `16.4%` to **`~85%`**!
  2. **Fusion F2 (Quaternion RNS Encode + Stationary Weight Reuse `R`):** One single fused Triton kernel reading `A` (4 components) once and writing all `L` centered `int8` `2N x 2N` panels in a single pass (`13.37 ms -> ~0.4 ms` floor!), AND amortizing stationary weight `B` across batch/reuse $R \ge 16$ cuts encode by `2×` again; packing all `L` channels into one batched GEMM collapses `L` GEMM launches to **`1` launch**.
  3. **Fusion F3 (E8 Encode): 1-Pass Warp-Register Conway–Sloane Shell-1 + `H128` + Bitonic-16 Null-Code-240:** One thread block per 128-dim block keeps all 128 floats in shared memory/registers: 7-stage in-register butterfly (`H128`), 8-float Conway–Sloane Type-A/B exact max in **41 register ops (0 LUT reads!)**, warp-shuffle 16-element bitonic sort + prefix argmax for Null-Code-240 -> **1 global read (256 B FP16) + 1 global write (18 B) = ~`0.015 ms` VRAM floor for 8,192 blocks (~`50×` faster than `0.779 ms` cuBLAS `240`-LUT, and ~`100×` faster than unfused PyTorch!)**.
  4. **Fusion F4 (E8 Attention Decode): Query-Side `H128` Fusion + Zero-Multiply Root Dot Product:** Apply `H128` ONCE to the query vector $q$ (amortized over sequence length $T$!), eliminating inverse `H128` on every KV cache token; decode dot-product directly from the 1-byte E8 root index as **2 signed adds (Type A) or 8 signed adds (Type B) + 1 FP16 multiply by $d$** (zero 240-entry LUT gather!).

---

## 5. `SOP-22` Forward Unlock Horizon (`U-1..U-4`) & Concrete Phase-2 Recommendation

- **`U-1` (`ESCALATE_TO_KERNELS_PR` — Highest Impact):** Implement the two **single-pass register-fused Triton kernels** for `Moissanite-Labs/kernels` (referencing `#103`, `#128`, `#130`):
  1. `triton_quat_m2_rns.py`: Fused Tier-A $b=0$ `M_2(F_p)` pack + `torch._int_mm` + fused Barrett/unpack/Top-Digit-Centered Signed Garner epilogue, benchmarked with full per-stage split AND 100% wide-`int` exactness check up to `N=1024`.
  2. `triton_e8_conway_sloane_h128_null240.py`: Single-pass register-resident `H128` + Conway–Sloane $O(1)$ Shell-1 + bitonic-16 Null-Code-240 encoder + query-fused zero-multiply decoder, targeting **>10× real silicon wall speedup** over brute-force 240-LUT `H64` while keeping `alpha = 1.0` spike retention at `18 B/128d`.
- **`U-2` (Cost Selector Upgrade for `kernels#128`):** Add `quat_m2_rns_tierA` (`354.83`b odd ceiling, `160.43`b Tier-A $b=0$, `8 N^3` single-GEMM, `N_max = 68,719`) and **explicit memory-pass amplification factor** ($\alpha_{\text{fusion}} = 1$ for Triton fused vs $\alpha_{\text{fusion}} \approx 34$ for unfused eager) into `arithmetic_cost_selector.py` — immediately explaining why unfused eager loses until `N > 2048` while fused Triton beats FP64 starting at `N = 256–512`!
- **`U-3` (`ESCALATE_TO_PROVER` — Pure-`Init` Lean Micro-Kernel Candidate):** Formalize (a) the exact ring isomorphism $\mathbb{H}(\mathbb{Z}/m\mathbb{Z}) \cong M_2(\mathbb{Z}/m\mathbb{Z})$ for odd $m$ + mod-4 ramification impossibility, (b) **Top-Digit-Centered Signed Garner Horner** exactness without `int64` overflow, and (c) **Conway–Sloane $O(1)$ Shell-1 E8 optimality** (`max_{r in E8_240} <v, r> = max(2(top1+top2), sum|v| - 2*odd_neg*min|v|)` universally over $\mathbb{Z}^8$!).
- **`U-4` (Honest Negative Control — `HOLD_NO_PR`):** Do **NOT** claim GPU speedups for unfused PyTorch RNS or unfused PyTorch Conway–Sloane E8; both are proved empirically slower than dense cuBLAS baselines on RTX 3080 (`44.85 ms` vs `3.93 ms` FP32 at `N=1024`; `1.450 ms` vs `0.779 ms` on E8) until fused into register-resident Triton/CUDA kernels!

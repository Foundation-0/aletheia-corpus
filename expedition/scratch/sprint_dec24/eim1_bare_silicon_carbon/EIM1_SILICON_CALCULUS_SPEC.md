# EIM-1 Bare-Silicon Calculus Specification (`ZeroBubble-Silicon-v1`)

**Purpose:** Formal specification of the four surviving bare-silicon operators extracted from the EIM-1 mathematical corpus after eliminating the five literal numerology traps (`SOP27_WHY_PEEL_EIM1_SILICON.md`), unified under static zero-search abstract-interpretation certification (`Mode.Infer -> Mode.Check`).

---

## 1. Operator Family & Exact Hardware Equations

### 1.1 Coupled-Interconnect & Sparse-Tensor Bus Layer (Axis A)

1. **Spatial-XOR Golden Cylinder Crosstalk-Avoidance Code (`FPC-CAC`, Miller-Coupled Metal Buses):**
   - **Physical Channel Model:** $W$ parallel adjacent on-chip wires with ground capacitance $C_g$ and neighbor Miller coupling capacitance $C_c = \lambda_c C_g$ ($\lambda_c \in [3, 5]$ on advanced nodes). For transition $\Delta x = x^{(t)} - x^{(t-1)} \in \{-1, 0, +1\}^W$, wire $i$ ($\Delta x_i \neq 0$) sees effective load
     $$C_{\text{eff}, i}(\Delta x) = C_g \Big(1 + \lambda_c \big[(1 - \Delta x_i \Delta x_{i-1}) + (1 - \Delta x_i \Delta x_{i+1})\big]\Big) \in \big[C_g,\; (1 + 4\lambda_c) C_g\big].$$
   - **Codebook Invariant:** Restrict $x \in \{0, 1\}^W$ so its spatial XOR derivative $y_i = x_i \oplus x_{i+1}$ ($0 \le i < W-1$) avoids `11` (equivalently $x$ avoids `010` and `101`).
   - **Exact Rate & Delay Multiplier:** $|S_W| = 2 F_{W+1}$ ($F_1=1, F_2=1, \dots, F_9=34 \implies |S_8| = 68 \ge 2^6$). Worst-case Miller coefficient drops from $4$ to $2$ across $S_W \times S_W$:
     $$f_{\max,\text{FPC}} / f_{\max,\text{NRZ}} = \frac{1 + 4\lambda_c}{1 + 2\lambda_c} \Big|_{\lambda_c=4} = \frac{17}{9} \approx 1.8889\times, \qquad \text{Net } (\text{bit/s/wire})\Big|_{W=8} = \frac{6}{8}\cdot\frac{17}{9} = \frac{17}{12} \approx 1.4167\times.$$
   - **Stateful 1-Step `4C`-Free Limit (`Q5` Pell Dual):** Adjacency $T_{\text{4C}} = \begin{pmatrix}1&1&0\\1&1&1\\0&1&1\end{pmatrix}$ over $\Delta x_i \in \{-1,0,+1\}$ forbidding $\Delta x_i \Delta x_{i+1} = -1$ has $\rho(T_{\text{4C}}) = 1 + \sqrt{2} = \sqrt{\lambda_2}$, matching EIM-1 `Q5` $2^{R_2} = 3 + 2\sqrt{2}$ per wire pair.
2. **Sparse Nonzero-Beat Activation Packet (`Q5 + CX-08`, `Dory 2.0 4B` `relu^2` FFN):**
   - Decompose length-$C$ (`C=16`) 16-bit vector with active density $p_{\text{nz}}$ (`1/10`) into a 16-bit presence header (`1` cycle) plus $k \sim \operatorname{Bin}(C, p_{\text{nz}})$ compacted nonzero words held across silent gaps (zero-return suppression):
     $$\mathbb{E}[\text{cycles/elem}] = \frac{1}{C} + p_{\text{nz}} = \frac{13}{80} = 0.1625 \implies \mathbf{\frac{80}{13} \approx 6.1538\times} \text{ bus speedup}, \quad \mathbb{E}[\text{trans/elem}]: \frac{38}{25} \to \frac{5337}{6400} \implies \mathbf{\frac{9728}{5337} \approx 1.823\times} \text{ data-wire switching cut}.$$

---

### 1.2 Bijective 3-Digit Odd-Radix SRAM Bank Swizzle (Axis B)

- **Target:** 32-bank $\times$ 4-byte (`128 B` period) shared memory / L1 scratchpad (`sm_86`, Apple M-series `32`-bank threadgroup memory).
- **Operator (`5` integer ALU ops, `0` LUTs, `0%` padding bytes):** For 32-bit word address $x = d_0 + 32 d_1 + 1024 d_2$:
  $$\operatorname{bank}(x) = \big(x + 23\,(x \gg 5) + 31\,(x \gg 10)\big) \mathbin{\&} 31.$$
- **Certified Properties:**
  1. *Row Bijection:* For every aligned 32-word row $[32r, 32r+31]$, $(x \gg 5)$ and $(x \gg 10)$ are constant, so $c \mapsto (c + \text{const}) \mathbin{\&} 31$ is a bijection (preserving `128 B` `LDGSTS.128` coalescing with zero extra SMEM bytes).
  2. *Power-of-Two Conflict Freedom:* `1`-way (`0` conflicts) at all $S = 2^k$ ($0 \le k \le 14$), fixing `WD-CSD v5`'s `S=128` (`512 B`, `4`-way under 2-digit XOR / `32`-way unswizzled) and `S=1024` (`4096 B`, `32`-way under 2-digit XOR).
  3. *Bounded Arbitrary-Stride Worst Case:* `8`-way worst case across all strides $1 \dots 1024$ and all unaligned bases $0 \dots 1023$ (`4.00x` worst-case throughput multiplier vs `32`-way for low-bits, 2-digit/3-digit XOR, and golden-angle rotation).
  4. *First-Choice Architectural Rule (`WD-CSD v5.1/v6`):* When `M=1` GQA query-broadcast suffices, bypass 2D SMEM transpose altogether via 1-row broadcast `LDS.128` (`1`-way hardware broadcast, `4 LDS.128`/cluster).

---

### 1.3 Generalized Sonogram Rolling `DEPBAR.LE` & `Q4` Jitter-Immunity Calculus (Axis C1)

- **Hardware Queue Law (`Law S2+w` on `sm_86`, exact $\frac{1}{8}$-cycle units $U=8$):**
  $$\theta_8 = (\text{occ}, \text{lds}, \text{lat}, \text{gap}, \text{pd}, w) = (32, 230, 2018, 128, 18, 36) \iff (4.0, 28.75, 252.25, 16.0, 2.25, 4.5)\text{ cycles}.$$
- **Rolling Depth-$C$ Sonogram Schedule ($N$ tiles of $4 \times 16\text{ B}$ per lane = `2048 B`/warp-tile):**
  $$\mathcal{S}_{\text{roll}}(N, C) = R^C \;\big(Q_{C-1}\, W\, R\big)^{N - C} \;\prod_{r=C-1}^{0} \big(Q_r\, W\big), \qquad C \ge C_{\text{knee}} = \left\lceil \frac{\text{lat} + 3\,\text{gap} + 4\,\text{pd}}{4\,\text{gap}} \right\rceil = 6.$$
- **Exact Invariants:**
  1. *Zero Empty-Queue Penalty (`w_hits == 0`):* In steady state, `Q_{C-1}` leaves $C-1 \ge 1$ groups in flight during `W`, and when $C \ge 2$ each epilogue `W` runs only 4 loads (`run <= 4`), so `hold = occ + w` **never** activates (`0` penalty cycles vs `224` hits = `1,008` wasted cycles in `C=8` `wait_group 0`).
  2. *`Q4` Two-Knee Max-Plus Jitter Slack Law (`4*pd = 9.00`-Cycle Contention Interval):* Because SMEM stores push back overlapping in-flight loads by $4\,\text{pd} = 9.00$ cycles, a transient DRAM stall $+h \ge 0$ on interior tile $r=16$ obeys the exact interval envelope
     $$(h - d_{\text{asymp}}(C))_+ \le \Delta T_{\text{end}}(h; C) \le (h - d_{\text{zero}}(C))_+, \qquad [d_{\text{zero}}, d_{\text{asymp}}]_{C=6} = \Big[\frac{247}{4}, \frac{283}{4}\Big] = [61.75, 70.75]\text{ cyc}, \quad [d_{\text{zero}}, d_{\text{asymp}}]_{C=8} = \Big[\frac{759}{4}, \frac{795}{4}\Big] = [189.75, 198.75]\text{ cyc}.$$
     Setting $C = 8$ sacrifices $18$ deterministic prologue cycles (`4,400.25` vs `4,382.25`) to buy $+128.00$ extra cycles of strict zero-bubble DRAM-jitter immunity (`0.00` bubble up to `189.75` cyc; asymptotic slack `198.75` cyc), strictly outperforming $C = 6$ whenever $\max_r h_r > 88.75$ cycles (matching recorded RTX 3080 silicon `4,490 < 4,506`).

---

### 1.4 `Q7` Zero-Wire Coset-Leader Syndrome Piggybacking ECC (Axis C2)

- **Mechanism:** Given linear binary base code $C \subseteq \mathbb{F}_2^n$ of minimum distance $d_{\min} \ge 4$ with parity-check matrix $H$, encode primary data $u \to c \in C$ and auxiliary tag $t \in \{0, \dots, M-1\}$ ($1 \le M \le n$) as $w = c \oplus e_t$ (`0` extra physical wires). Receiver computes standard syndrome $s = H w$:
  - $s = H_t$ ($t < M$) $\implies$ fault-free decode `(c = w ^ e_t, tag = t)`;
  - $s \notin \{H_0, \dots, H_{M-1}\}$ $\implies$ fail-closed error trap!
- **Closed-Form Detection Theorems:**
  - **Law ECC-1 (`d_min = 4` Extended Hamming `[2^m, 2^m - m - 1, 4]`):**
    $$D_{1\text{-bit}}(M) = 1, \qquad D_{2\text{-bit}}(M) = \frac{n - M}{n - 1}.$$
  - **Law ECC-2 (`d_min >= 6`, e.g. `BCH [64, 45, 8]`, `BCH [64, 51, 6]`, `Lear [64, 27, 8]`):**
    $$D_{1\text{-bit}}(M) = 1, \qquad D_{2\text{-bit, total}}(M) = 1 - \frac{2(M - 1)}{n(n - 1)}, \qquad D_{2\text{-bit, primary}}(M) = 1 \;\;(\forall M \le n).$$

---

## 2. Static Zero-Search Abstract-Interpretation Integration (`Mode.Infer -> Mode.Check`)

Every hardware deployment of `ZeroBubble-Silicon-v1` emits a static exact-rational `ProofCertificate` verified in linear time (`0` floats, `0` search, `0` SMT, `0` `assume`) checking:
1. `FPC-CAC` coupled-bus net bandwidth multiplier $\frac{|b|}{W}\frac{1+4\lambda_c}{1+2\lambda_c} \ge \tau_{\text{bus}}$;
2. Async DMA schedule slack $d_r(C) \ge H_{\text{jitter,max}} \implies p_{\text{end}} \subseteq [0, 0]$ (`0`-bubble guarantee);
3. Coset-tagged ECC distance separation $d_{\min}(C) - 2 \ge 4$ (`0` primary corruption under 2-bit faults) and $D_2(M) \ge \tau_{\text{ecc}}$.

---

## 3. Target Repo Integration Seams & Stage-2 Kill Gates

- **`SiliKernels` (`include/silikernels_v2_contracts.h`):** Add optional `M=4` (`+2` tag bits, `100%` 1-bit / `80%` 2-bit fail-closed detection) coset-tag helpers on existing `[16, 11, 4]` SECDED descriptors + `bank_skew_23_31(x)` inline helper (`0` extra instructions beyond 2 shifts/muls/adds).
- **`Moissanite-Labs/kernels` (`WD-CSD v6` & `Stage-3` chunked prefill):** Use `C=8` rolling `DEPBAR.LE 7` (`0` `w`-hits, `189.75`-cyc strict zero-bubble / `198.75`-cyc asymptotic jitter cushion) for `M > 1` async KV/tile streaming and `bank_skew_23_31` whenever 2D SMEM staging strides exceed `128 B`.
- **Stage-2 Hardware Kill Gates:** (KG-S1) Live `sm_86` `M=16` transpose microbench must confirm `>=3.5x` speedup for `skew_23_31` over `xor_2digit` at `S=1024` (`4096 B`); (KG-S2) `C=8` rolling `DEPBAR.LE` must beat `wait_group 0` by `>=1.45x` on `N=64` `2048 B` tiles with `0` bit mismatches.

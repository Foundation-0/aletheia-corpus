# `Track S137` (`EXP-Q28b` / `PREREG-W12`) — Pure-$\mathbb{Q}$ 3-Tier `VRAM/RAM/NVMe` Zipf MoE Residency, `#734` `auto-mtp` $\gamma$-Draft Upload-Amortization Law, & `siliquant` `4.5 bpw` `A_16` SECDED + `.sys` BER Canary

- **Protocol / Preregistration Lock:** `PREREG-W12` (`notes/portals_wave12_2026_11_26/PREREG_WAVE12_FRONTIER_SYNTHESIS.md`, SHA-256 `08ce3b2a752107b17fa67c3f530b6d28706b5115fc01349f146aaf18fa74f031`)
- **Upstream Anchor:** `Helldez/BigMoeOnEdge @ 67d6d85388` (`Apache-2.0`, `gh_Helldez_BigMoeOnEdge.txt` SHA-256 `4e25cc10daaf6a799a46e0d4512cbb10de1abcf760864323aefb26639b253a59`) — `8 GB VRAM + 31 GB RAM` benchmarks (`Qwen3.6-35B-A3B` `21 GB` RAM+GPU cache = `37–44 tok/s`; `Qwen3.8-Flash-Next 125B` `66 GB` flash+GPU cache = `16 tok/s`) & `#734` `feat/auto-mtp`.
- **Execution Environment:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`), 100% pure Python 3 stdlib (`int` / `Fraction`, **zero IEEE-754 floats in AST**, zero bare `assert`s, **zero uncontrolled laptop energy or power claims**).
- **Canonical Certificate (`s137_bigmoe_tier_secded_certificate.json`):** `certificate_sha256 = 01d9d66f1d4f31cad855b8569aefe930b685022aeb84bf3bfc7ee908dc513bd0` — **Literal Locked Verdict (`Law 4`): `CONFIRMED`**.

---

## 1. `G1` — Exact Pure-$\mathbb{Q}$ 3-Tier (`VRAM` $\supset$ `RAM` $\supset$ `NVMe`) Zipf MoE Residency & Roofline

Using a single unified `8 GiB VRAM + 31 GiB RAM + PCIe Gen4 + NVMe` hardware envelope over exact $\mathbb{Q}$ (`C_vram = 13/2 GB = 6.5 GB` usable after CUDA/KV, `C_ram = 25 GB` usable after OS/runtime, `B_vram = 360 GB/s`, `B_pcie = 16 GB/s` effective pinned H2D DMA, `B_nvme = 5 GB/s` effective random-block Gen4 NVMe, exact harmonic Zipf skew $s = 1$, **zero per-model fudge factors**):

| Model & Quantization | Exact `bpw` ($\mathbb{Q}$) | Disk (`GB`) | Tier Allocation `(VRAM, RAM, NVMe) / E` | Exact Zipf Hit `(p_vram, p_ram, p_nvme)` | Decode Ceiling (`tok/s`) | `BigMoeOnEdge` Anchor (`8 GB + 31 GB`) | Rel. Error (`<= 20%` Gate) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`Qwen3.6-35B-A3B` (`Q4_K_M`)** | `97/20` (`4.850`) | `21.22` | `(36, 92, 0) / 128` (`RAM+GPU`) | `(76.84%, 23.16%, 0.00%)` | **`43.32`** | `37–44` (mid `40.5`) | **`6.96%` (`PASS`)** |
| **`Qwen3.6-35B-A3B` (`siliquant A_16`)** | `9/2` (`4.500`) | `19.69` | `(39, 89, 0) / 128` (`RAM+GPU`) | `(78.29%, 21.71%, 0.00%)` | **`49.06`** (`+13.27%` vs `Q4_K_M`) | `0 B` extra SECDED | — |
| `Qwen3.6-35B-A3B` (`FP16`) | `16/1` (`16.000`) | `70.00` | `(8, 47, 73) / 128` (`flash+GPU`) | `(50.02%, 34.52%, 15.45%)` | `3.63` (`13.5x` slower) | Flash overflow | — |
| **`Qwen3.8-Flash-Next 125B` (`66 GB`)** | `528/125` (`4.224`) | `66.00` | `(44, 196, 272) / 512` (`flash+GPU`) | `(64.15%, 24.75%, 11.10%)` | **`16.32`** | `16` | **`1.99%` (`PASS`)** |
| **`Qwen3.8-Flash-Next 125B` (`siliquant A_16`)** | `9/2` (`4.500`) | `70.31` | `(41, 184, 287) / 512` (`flash+GPU`) | `(63.13%, 24.83%, 12.04%)` | **`14.56`** (`+14.07%` vs `Q4_K_M`) | `0 B` extra SECDED | — |
| `Qwen3.8-Flash-Next 125B` (`Q4_K_M`) | `97/20` (`4.850`) | `75.78` | `(38, 170, 304) / 512` (`flash+GPU`) | `(62.02%, 24.78%, 13.19%)` | `12.76` | — | — |
| `Qwen3.8-Flash-Next 125B` (`FP16`) | `16/1` (`16.000`) | `250.00` | `(7, 51, 454) / 512` (`flash+GPU`) | `(38.04%, 30.12%, 31.84%)` | `1.97` | Flash dominated | — |

**Key Structural Result:** Replacing unverified `Q4_K_M` (`4.85 bpw`) with `siliquant A_16 Block-H4` (`9/2 = 4.50 bpw`) simultaneously lifts steady-state decode speed by **`1.1327x` (`+13.27%`) on `35B-A3B`** and **`1.1407x` (`+14.07%`) on `125B`** (via both higher hot-VRAM expert count and `-7.22%` streamed tile bytes) **while embedding `[16,11,4]` SECDED at `0 B` extra parity cost**.

---

## 2. `G2` — Exact `#734` `auto-mtp` $\gamma$-Draft Upload-Amortization Law & Crossover $\gamma^*$

For baseline step latency $T_0 = T_{\mathrm{vram}} + T_{\mathrm{stream}}$, draft-head time $c_{\mathrm{draft}}$, verify batch slope $\beta$, and marginal cold-expert union factor $u_{\mathrm{cold}} \in [0, 1]$, the $(\gamma+1)$-token verification cycle obeys the exact rational identity:
$$T_{\mathrm{mtp}}(\gamma) = \gamma\,c_{\mathrm{draft}} + (1 + \beta\gamma)\,T_{\mathrm{vram}} + (1 + u_{\mathrm{cold}}\gamma)\,T_{\mathrm{stream}} = T_0(1 + \gamma\kappa), \quad \kappa := \frac{c_{\mathrm{draft}} + \beta T_{\mathrm{vram}} + u_{\mathrm{cold}} T_{\mathrm{stream}}}{T_0}.$$
With exact expected accepted tokens $E[\mathrm{tok}(\gamma, \alpha)] = \sum_{j=0}^{\gamma} \alpha^j \in \mathbb{Q}$, **`auto-mtp` strictly beats batch-1 streaming for some $\gamma \ge 1$ if and only if $\alpha > \alpha_{\min} := \kappa$**:

| Regime | Cold Union $u_{\mathrm{cold}}$ | Exact Threshold $\alpha_{\min} = \kappa$ | Acceptance $\alpha$ | Optimal $\gamma^*$ | Exact Speedup $S(\gamma^*, \alpha)$ | `#734` Self-Gate |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `35B-A3B A_16` (`16 GB/s` PCIe) | `1/4` | `0.2309` | `1/5` (`0.20`) | **`0`** | `1.0000x` | **DISABLED (`Law-5` low-$\alpha$)** |
| `35B-A3B A_16` (`16 GB/s` PCIe) | `1/4` | `0.2309` | `1/2` (`0.50`) | **`1`** | `1.2186x` | **ENABLED** |
| `35B-A3B A_16` (`16 GB/s` PCIe) | `1/4` | `0.2309` | `7/10` (`0.70`) | **`2`** | `1.4982x` | **ENABLED** |
| `35B-A3B A_16` (`16 GB/s` PCIe) | `1/4` | `0.2309` | `4/5` (`0.80`) | **`4`** | **`1.7476x`** | **ENABLED** |
| `35B-A3B A_16` (`16 GB/s` PCIe) | `1/4` | `0.2309` | `9/10` (`0.90`) | **`8`** | **`2.1516x`** | **ENABLED** |
| `125B A_16` (flash-streamed) | `1/4` | `0.2456` | `4/5` (`0.80`) | **`3`** | **`1.6996x`** | **ENABLED** |
| **`Law-5` Uniform Routing** | **`1/1`** | **`0.8277`** | `4/5` (`0.80`) | **`0`** | `1.0000x` | **DISABLED (no upload reuse)** |
| PCIe Sensitivity (`u=1/8, α=4/5`) | `1/8` | `0.1463` (`8 GB/s`) vs `0.1887` (`32 GB/s`) | `4/5` | `4` vs `4` | **`2.1204x` vs `1.9158x`** | Slower PCIe raises MTP gain |

**Law-5 Obstructions Proved:** (1) Whenever $\alpha \le \kappa$, **every** $\gamma \ge 1$ is strictly slower than batch-1 (`#734`'s exact self-gating criterion). (2) Under uniform independent expert routing ($u_{\mathrm{cold}} = 1$), $\kappa = 0.8277 > 0.80$ destroys amortization even at `80%` draft acceptance — proving Zipf topic locality ($u_{\mathrm{cold}} < 1$) is mathematically required for MoE upload amortization.

---

## 3. `G3` — Streamed-Expert Integrity (`siliquant` `A_16` `[16,11,4]` SECDED + `.sys` Canary + `Weft` `16 B` Rollback)

- **Exact `4.5 bpw` Zero-Overhead Layout:** `8 B` payload (`16` 4-bit weights) + `1 B` shared scale = `9 B / 16 weights = 9/2 bpw` with **`0 B` extra parity** (`[16,11,4]` extended Hamming SECDED resides inline inside the `16` nibble-LSB bits).
- **Exhaustive Pure-Integer Bit-Level Fault Injection:**
  - **Clean streamed tile (`4` `A_16` blocks = `64` weights):** `0` false alarms, `0` PCIe canary writes, `0` matvec residual.
  - **Exhaustive `16/16` single-bit LSB flips (`bit 0..15`):** **`16/16` (`100%`) silent `SEC` repair**, `0` max matvec residual.
  - **Exhaustive `120/120` double-bit LSB flips ($\binom{16}{2} = 120$ pairs):** **`120/120` (`100%`) `DED` detection**, triggering `Weft` `16 B` $\Pi_{t_0}$ (`4 x int32` exact integer quaternion) rollback + clean tile re-fetch with **`120/120` (`0` drift) exact recovery**.
- **Exact Control-Plane Overhead vs. `<= 2%` (`1/50`) `PREREG-W12` Kill Gate:**
  - `35B-A3B A_16` (`320` active tiles $\times$ `4 B` `.sys` canary + `40` layers $\times$ `16 B` `Weft` checkpoint = `1,920 B/tok`): **`0.000161%`** (`> 12,400x` below `2%` kill gate!).
  - `125B A_16` (`480` active tiles $\times$ `4 B` + `48` layers $\times$ `16 B` = `2,688 B/tok`): **`0.000198%`** (`> 10,100x` below `2%` kill gate!).
- **Honest `Law-5` Scope Boundary:** Inline `[16,11,4]` nibble-LSB SECDED protects `16/16` single-bit and `120/120` double-bit faults on the `16`-bit LSB plane (`1/4` of payload bits); upper bits `1..3` require folded or epoch-rotated parity planes.

---

## 4. Verification & Reproduction

```bash
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_s137_bigmoe_tier_secded.py --check s137_bigmoe_tier_secded_certificate.json
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 ${flags} test_s137_bigmoe_tier_secded.py
done
```

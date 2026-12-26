# Dual-Set EIM-1 `SOP-27` Why-Peel, 7-Pillar Convergence & `$0` CPU Stage-1 Verification (`LPI-335f` / `KG-335G`)

**Date:** `2026-12-24` · **Agent:** `eim1-why-peel-braider` (`Gemini Neon XHigh`) · **Cloud Spend:** `$0.00` (CPU-only, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `R4` 3-mode bit-exact under `systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0`, `RssAnon 460.6–493.8 MiB`, `0` bare asserts)

**Companion Artifacts (All Verified on Disk):**
- **Deliverable 1 (Strictly `H4`-Clean Pure-Math Blog Addendum for `Foundation-0/math0`):** `scratch/sprint_dec24/eim1_opus56_analysis/EIM1_DUAL_SET_WHYPEEL_PURE_MATH.md` (`H4_HITS=0`, `EXTRA_BRAND_HITS=0`, `verify_apros_gate.py --strict --dupes`: `0` fail / `0` warn, `aletheia audit-check`: `PASS`, SHA-256 `ee5713be7f29627bba1972678a4403966d65b658f1207e80bd3cea8280f77e05`).
- **Turn-0 Set-2 Interposition JSON (`SOP-19`):** `scratch/sprint_dec24/kg335g_probe/interpose_set2.json` (`b195ebafb495f4d9...`).
- **Self-Contained `$0` CPU Verifier (`KG-335G-1..5`):** `scratch/sprint_dec24/kg335g_probe/probe_kg335g_dual_whypeel.py` (`109022f2921d6ec9...`).
- **3-Mode Bit-Exact Stage-1 Results & Checksums:** `scratch/sprint_dec24/kg335g_probe/KG335G_RESULTS.json` (`b099d5185a2b860aef69c78d9b2887d8f0bc70a9c862241b3599312a97990a43`) and `scratch/sprint_dec24/kg335g_probe/SHA256SUMS`.

---

## 0. Executive Verdict & `KG-335G-1..5` Stage-1 Master Table

Braiding **Set 1** (first-pass excavation, Astra `KG-335D`, `math0` PR `#325`'s `13` Lean 4 theorems / `188,445` checks, `LPI-335b` `KG-335E` multi-scale binary rasters, and `LPI-335c` `Daughter` `KG-335F` forensics) with **Set 2** (Opus 5.6's independent algebraic pass: Pisano period $\pi(q)$ golden clock, `129×20` raster dating, Entry 31 Sturmian `8:5` word, `(max, |·|)` 1-bit duality, Bronze Dials `|argmin|=1` uniqueness, and 4 skeptical audit fixes) resolves their meta-divergence into **five certified mathematical bedrocks** and yields **1 `PROMOTE` + 4 sharply scoped `MODIFY` verdicts** across our live tracks (with explicit Law-5 negative kills on every over-reach!):

| Probe | Bare Dual-Set Operator -> Target Track | Verdict | Headline Measured Result (`KG335G_RESULTS.json`) | Law-5 Boundary / Negative Control Caught | Evidence Tag |
| :--- | :--- | :---: | :--- | :--- | :--- |
| **`KG-335G-1`** | `(max, \|·\|)` 1-Bit Waiting-Beating Duality -> Speculative Pipelining & `Dory 2.0` `k=1..4` Stopping | **`MODIFY`** | **Async pipelined (`max`):** keeping `sign(t_draft - t_verify)` cuts bubble **`-14.68%`** (`0.2939 -> 0.2507`), lowers `\|K-K*\|` (`0.3125 -> 0.2600`), lifts throughput `+0.69%` vs magnitude-only bystander (`+12.3%` vs static `K=4`). **`Dory 2.0` loops (`4,000` trajs):** `sign(dm)` adds **`+12.48 pp`** vs `\|dm\|` (`78.72% -> 91.20%`) and **`+7.63 pp`** over direct margin (`87.67% -> 95.30%` @ `k_bar=2.75`, matching `k=4` oracle `95.30%` at `31.25%` fewer loops!). | **KILLED on serial synchronous speculation (`T = t_draft + t_verify`):** balancing `t_draft == t_verify` wins only **`1/12`** profiles vs exact `astra-w6u` DP (**mean `-14.01%`, worst `-48.98%`**!). Keep `astra-w6u` / `AdaSpark` for serial decode. | `[EXACT]` + `[SIMULATED]` |
| **`KG-335G-2`** | `\|argmin\|=1` Unique Extremal Capacity (Zero-Slack Boundary) -> Real `Qwen2.5-1.5B` `down_proj` `W4A16_g128` `WT2` Blowup | **`MODIFY`** | **Real `Qwen2.5-1.5B` (`28L`, `1,960` `g=128` groups, disjoint `WT2-test` cal / `WT2-val` eval, `FP32 = 10.5292`, `All-W4-unw = 11.7427`):** Top-20 worst groups have median `#1/#2` channel energy ratio **`2,305.4×`** (max **`60,902.2×`**) vs **`1.571×`** background! Pinning top-`5%` (`98` groups): `extremal_peak_x_uniq` hits **`11.1310`** (`50.41%` cut), beating `raw_mag` (`11.7404`, `0.19%`), `h_diag_energy` (`11.1639`, `47.69%`), and edging `h_diag_mse` (`11.1331`, `50.23%`) — while **pure scale-free `#1/#2` ratio alone** cuts `40.65%` (`11.2494`, `96.09%` eval MSE)! **Layer-level breakthrough (`pin 6/28L`):** scale-invariant `extremal_uniq_top6` (`[1,2,26,5,4,23]`) hits **`10.9649` (`64.09%` cut)**, crushing `hdiag_mse_top6` (`11.1066`, `52.42%`) by **`+11.67 pp`** because `H_diag` MSE over-weights late-layer scale (`L24..27`)! | **KILLED weight-only uniqueness (`0` activations):** `weight_only_max2` (`11.6865`, `4.63%` cut; `cap5=0.14%`) and `weight_only_col_isolation` (`cap5=36.8%`) fail without $\Sigma = \mathbb{E}[x^\top x]$ (confirming `LPI-333`). Note `all_w4_hdiag` (`0%` pinned) still hits `10.9972` (`61.43%` cut) at `0` FP16 overhead! | `[MEASURED-CPU: Qwen2.5-1.5B]` |
| **`KG-335G-3`** | Sturmian `8:5` / Three-Distance Interleaving -> `Dory 2.0` (`23:6` / `R`-block `11:3`) & Real `Qwen2.5-1.5B` `W4/FP32` Layer Pinning | **`MODIFY`** | **Homogeneous `Dory 2.0` catch (`PROMOTE`):** NVIDIA's actual `R` block (`GGGAGGGAGGGAGG`) has cyclic gaps **`[3, 3, 5]`** (`discrepancy = 2`), causing a **`5`-GDP loop-seam horizon** for `k = 2, 3, 4`! Re-phasing `R` to cyclic Sturmian `GGAGGGGAGGGAGG` (`[3, 4, 4]`, `discrepancy = 1`) + `I/O` holds **`max_G == 4`** strictly for ALL `k = 1..4`, cutting worst-case analytic forgetting `0.4095 -> 0.3439` and rank-3 GDP worst-case memory loss `0.6718 -> 0.6330` (and mean loss `0.2737 -> 0.2713` at `k=4`), while crushing periodic (`0.8810`) & clustered (`0.9962`)! | **KILLED on heterogeneous real `Qwen2.5-1.5B` `W4/FP32` `pin6L`:** `pin6L_sturmian` (`11.5226`, `18.14%` cut) and `sturmian_inc0` (`11.5533`, `15.61%`) lose badly to `hdiag_mse_top6` (`11.1066`, `52.42%`), `extremal_uniq_top6` (`10.9649`, `64.09%`), and `clustered_front` (`10.7973`, `77.91%`)! | `[EXACT]` + `[SIMULATED]` + `[MEASURED-CPU: Qwen2.5-1.5B]` |
| **`KG-335G-4`** | Pisano Period $\pi(q)$ Modular Aliasing -> Looped State / `RoPE` / Sparse Block Strides | **`MODIFY`** | **Exact traps certified:** $\pi(2^m) = 3\cdot 2^{m-1}$; `q = 199` collapses to $\pi = 22$ (`0.056%` state coverage); **`q = 144` collapses to $\pi = 24$** (`0.116%` coverage, `6× < q`). **Quantized `RoPE` (`L=512`):** `q=64` hits **`8`** exact aliases (`24` near `>0.95`, RMS `0.5564`) and `q=144` hits **`3`** exact aliases (`10` near, RMS `0.4943`), whereas **`coprime_primes`** hits **`0` exact / `0` near / `0.1550` RMS** (beating standard irrational `RoPE` `0.3742` RMS!). **Golden-ratio coprime sparse strides** beat `pow2` stride-8 on **`4/5`** windows (at `W=512`: stride `317` gap `49` / `D*=0.1035` vs stride `8` gap `392` / `D*=0.7656`, **`8×` gap cut**!). | **KILLED on continuous contractive `Dory 2.0` FP32 GDP:** verified `min det A_t = 4.57e-4 > 0`, `max \|\|A_t\|\|_2 = 0.9885 < 1`, strict monotone norm decay over 100 steps -> **`0` Pisano modular aliasing** in continuous contractive GDP! | `[EXACT]` + `[SIMULATED]` |
| **`KG-335G-5`** | Wedding Vow `1/7` Overlap Fragility vs Coset & Zero-Hole Separation -> `LPI-333b` Passive Ternary + Active MCP Overlay | **`PROMOTE`** | **Exact $\mathbb{F}_2^7$ Vow:** `112/784 = 1/7` (`14.29%`) detected, `672/784 = 6/7` (`85.71%`) silent dual corruption. **Extended `[8,4,4]` parity guard:** **`896/896 = 100%`** detected, **`0` silent dual corruption** at `1/8` (`12.5%`) rate cost. **Passive Ternary (`63.27%` zeros, `64×128`) + `15%` MCP overlay:** Raw additive clip collides on **`37.15%`** of active slots (`991` base + `223` ctx corrupted, `0.3517` base rel-MSE). **`LPI-333b` Zero-Hole Mask (`TBR-8`):** **`0` base / `0` ctx errors**, `0.0%` 1-bit dual corruption (`q=28.91% > 13.28%`, `5.694` bits/entry). **Hadamard `H_128` (`96/32`) Orthogonal Coset:** **`0.000000`** superposition cross-talk rel-MSE (`fro=4.33e-6`), exact recovery (`<=4.2e-6`) at `0.2618` mode-split trade-off! | Rate/capacity conservation wall: removing `6/7` silent dual corruption strictly requires either disjoint zero-hole mask metadata (`5.69 b/entry`) or orthogonal parity/subspace capacity (`1/8` parity bit or `25%` Hadamard modes). | `[EXACT]` + `[SIMULATED]` |

---

## 1. Dual-Set `SOP-27` Why-Peel & Meta-Divergence Synthesis (Set 1 + Set 2)

*(The strictly `H4`-clean pure-mathematics formulation of this peel resides in `scratch/sprint_dec24/eim1_opus56_analysis/EIM1_DUAL_SET_WHYPEEL_PURE_MATH.md`, verified `H4_HITS=0`, `EXTRA_BRAND_HITS=0`, `apros --strict --dupes`: `0` fail / `0` warn, SHA-256 `ee5713be7f29`.)*

### 1.1 Why Set 1 and Set 2 Found Orthogonal Halves of the Same Truth
Running an independent second pass (Set 2) against our first-pass + Astra + `LPI-335b`/`c` + `math0#325` findings (Set 1) uncovered a structural duality in frontier mathematical analysis:
- **Set 1 (Statistical / Interior Scaling Lens)** asked: *How many bits, waves, or operations does a sparse empirical trace cost, and where does it beat tightened random nulls?* That lens naturally discovered **interior occupancy & signal-processing laws**: `q > (a+1/C)/8` (`1,268 < 1,280`), Catalan fiber rates $R_B$, `77.7%` temporal burst clustering (`40.31%` `WBR-8` saving), dyadic `OR`-mipmap exact pruning (`6.39×/3.90×` + killing monotonic `99.94%` saturation), 8-token `XOR` regime-boundary piano rolls (`AUC = 0.9977`, `TWCR-v1` `53.47×` wire), `Daughter`'s `PostBlock-Shift-Ptr` (`A4`) + `LogPower-Pos` (`A9`) + offline-folded `E_0`-bridge (`A11`), and the honest kills of `OSR=1` 1-bit $\Sigma\Delta$ (`253.8×` MSE), software `SMBR-8` on `G6` (`0.395%` voids), and `VarnSpec` greedy roots (`0/16`).
- **Set 2 (Exact Algebraic / Boundary Rigidity Lens)** asked: *What exact ring, minimal automaton, single algebraic identity, or exact counting bound governs this object, and where does a borrowed label fail?* That lens naturally discovered **boundary invariants and premise errors**: Galois-conjugate Pisano periodicity $\pi(q)$ (`24`-year return set = exact `10`-minute `1/144` grid; failure at norm `+1` $\varphi^2$ and tribonacci `26/27`), `18–66 s` raster dating & `57.3–57.9 min` true silence, Entry 31's exact `13`-letter `8:5` Fibonacci Sturmian word, the `(max, |·|)` 1-bit quotient identity `w_A + w_B = |x - y|`, Bronze Dials `1+8+8+34+108 = 159` with **`|argmin| = 1` zero-slack extremal uniqueness**, and 4 skeptical fixes (wedding vow is matrix/coset embedding spending error correction at `1/7` detection / `6/7` dual corruption rather than locked-position wet-paper coding; `ROT13+ROT5` & `[64,27,8]` lie outside the trimmed dossier; `926` is UI page count vs `16..28` minimal states; participants had UTC clocks & an ordered board so clocklessness was the wrong causal bedrock).

### 1.2 Five Certified `T4` Mathematical Bedrocks (`L1 -> L5` Deterministic Halt, 0 Metaphysics)
Applying the 4-test `T1..T4` false-bedrock sieve across BOTH sets removes every medium artifact (`T1`: UTF-8 3-byte Braille tax, `926` UI pages, `128×128` LUT, `1,440 = 10 F_12` coincidence, Darwin `衣/穿` slip, poetry tags) and leaves five irreducible bedrocks — each now experimentally tested on our live systems in `KG-335G-1..5`:
1. **Tropical-Norm Quotient (`(max, |·|)` 1-Bit Loss):** `w_A + w_B = |x - y|` collapses signed order to strictly 1 hidden bit (`KG-335G-1`).
2. **Extremal Cardinality Obstruction (`|argmin| = 1` Zero-Slack Boundary):** Unique extremal capacity leaves `0` slack and zero redundant fallback (`KG-335G-2`).
3. **Modular Orbit vs. Discrepancy Duality ($\pi(q)$ vs. Sturmian $p(n)=n+1$):** Norm-`-1` unimodular orbits over $\mathbb{Z}[\varphi]$ collapse onto Pisano return grids (`144 -> 24`), whereas irrational rotations yield discrepancy-`1` Sturmian schedules (`KG-335G-3` & `KG-335G-4`).
4. **Two-Scale Sparse Support Theorem:** Hierarchical bitmaps beat flat rasters iff $mq + f_0 > 1 + 1/C$; coarse `OR`-envelope `XOR` beats L2 jumps (`AUC = 0.9977`), while monotonic cumulative `OR` saturates at `99.94%` (`KG-335A/E`).
5. **Exact Coset Separation vs. Superposition Fragility:** Perfect-code coset tiling (`16·7 = 112`) caps single-flip detection at `1/7` with `6/7` silent dual corruption; eliminating dual corruption strictly requires disjoint support or an orthogonal parity/subspace dimension (`KG-335G-5`).

---

## 2. Turn-0 `portal_ingest_interpose.py` Audit & Full `7/7` Pillar Convergence Matrix (`SOP-19` / `SOP-16` / Law 5)

Running `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py` on Set 2's domain-stripped bare operators (`kg335g_probe/interpose_set2.json`) triggered **`2/7` pillars automatically** (`optimization_quantization`: score `2` [`convex_covering_packing`]; `pure_math_formal`: score `1` [`formal_lean_certificate`]) and returned **`8` verified RAG hits** (`tradition:T1_islamicate_golden_age`, `track-s21a-conformal-coxeter-shells`, `track-s19a-torus-activity-tomography`, `track-s17-zone-canon-sylvester-inertia`, `track-s95-aletheia-specialist-foundry`, `track-s172-laminar-data-flow-stage1`, `track-s72b-two-level-saddle-point-lean4`, `track-s180-silinative-holosphere-s1`).

Completing the mandatory **`7/7` Law-5 Exact-Operator / Obstruction Audit** (braiding Set 1 + Set 2 with `Dory 2.0` [`LPI-336`], `Neutrino-2` [`LPI-337`], `CrystalSpec v6/v7`, and `LPI-333b`):

| Pillar | Exact-Operator Convergence (`PROMOTE` / `MODIFY`) | Explicit Law-5 Obstruction / Homonym Kill (`0` Smuggling) |
| :--- | :--- | :--- |
| **1. Optimization & Quantization (`SiliQuant` / `Weft` / `CrystalSpec` / `LPI-333b`)** | **(a) `KG-335G-2` Scale-Invariant Boundary Uniqueness (`#1/#2` ratio):** Captures `Qwen2.5-1.5B` `down_proj` early-layer `\|argmax\|=1` bottlenecks (`2,305×` median uniqueness on top-20 blowup groups!), beating `H_diag` MSE by **`+11.67 pp`** on `6/28`-layer pinning (`10.9649` vs `11.1066`) and edging it on `5%` group pinning (`11.1310` vs `11.1331`) — directly informing `CrystalSpec v6` (`WT2=1.1227x`) and `Dory 2.0` `G1` pinning! **(b) `KG-335G-5` Zero-Hole + Orthogonal Coset Overlay:** Solves `LPI-333b` passive ternary (`62.6–63.3%` zero holes) + active MCP context overlay at **`0%` base/ctx corruption** vs `37.15%` additive collision! **(c) `Daughter` `A11` offline-folded `E_0`-bridge** (`-56.9%` rare NLL, `0%` decode cost). | **KILL** weight-only uniqueness (`4.63%` cut without $\Sigma$); **KILL** free `Ham(7,4)` syndrome multiplexing (`6/7` silent dual corruption); **KILL** Sturmian uniform spacing for heterogeneous `W4/FP32` layer pinning (`18.14%` vs `64.09%`!). |
| **2. Architecture & Silicon (`Dory 2.0` `LPI-336` / `Neutrino-2` `LPI-337` / `CrystalSpec v7` / `SiliKernels`)** | **(a) `KG-335G-3` Sturmian Cyclic `R`-Block (`11:3` -> `[3,4,4]`):** Cuts NVIDIA `Dory 2.0`'s exact `5`-GDP loop-seam gap down to `4` for all `k=1..4` (`sim_w 0.6718 -> 0.6330`, beating `Dory 2.0` actual at `0` extra GQA layers!). **(b) `KG-335G-1` 1-Bit Signed Stopping:** Cuts async pipelined bubble `-14.68%` AND lifts `Dory 2.0` `k=1..4` early-exit accuracy `+7.63 pp` over direct-margin (`95.30%` @ `k_bar=2.75`, complementing `TWCR-v1` `relu2` `XOR`!). **(c) `KG-335G-4` Coprime-Prime RoPE & Golden Sparse Strides:** Eliminates `q=64/144` LUT aliasing (`0` aliases, `0.155` RMS) and cuts sparse-block max gap `8×` (`392 -> 49` at `W=512`). **(d) `Daughter A4/A9/A11` × `Neutrino-2` `SuffixAutomaton + Tier-1` (`KG-337B`)**. | **KILL** 1-bit `max`-balance rule on **serial** synchronous speculation (`1/12` wins, `-14.01%` mean vs `astra-w6u` DP); **KILL** Pisano modular aliasing claims on **continuous contractive** `Dory 2.0` FP32 GDP (`det > 0`, `\|\|A_t\|\|_2 < 1`, monotone decay); **KILL** software `SMBR-8` on `G6` (`0.395%` voids) and `OSR=1` 1-bit $\Sigma\Delta$ buses (`253.8×` MSE). |
| **3. Pure Math & Formal Proofs (`Foundation-0/math0` / `quotient-lp-bounds` / `incentre-lattices` / `tropical-minplus-certs`)** | **Exact Maps:** (i) *Marionettes* `x_v - x_u >= c_uv` & Theorem 5 free/frozen split = exact max-plus dual of Karp min-plus potentials & `quotient-lp-bounds` Farkas active faces; (ii) `Ham(7,4)` `16·7 = 112` ball tiling = discrete $\mathbb{F}_2$ analogue of `incentre-lattices` `CaB6` packing attainment & `math0` `H(3,4)` two-singleton shell double-counting; (iii) `EIM1_DUAL_SET_WHYPEEL_PURE_MATH.md` (`H4=0`, `apros 0/0`) ready for `math0` blog post `05` (`LPI-338`) alongside `math0#325` (`13` Lean 4 theorems). | **EXPLICIT HOMONYM KILLS:** (1) *Marionettes* frozen-theatre "rigidity" (1D linear max-plus equalities) `!=` `incentre-lattices` Euclidean bar-joint rigidity (quadratic `\|\|p_i - p_j\|\|^2 = d_ij^2` in $\mathbb{R}^n$); (2) **ZERO Cayley / polar operators** in Set 1 or Set 2 (golden clock is hyperbolic `det = -1` in $GL_2(\mathbb{Z})$; `det = +1` $\varphi^2$ breaks periodicity!). |
| **4. Bio & Connectome (`S102` MaleCNS / `S20c` Biosignals)** | Set 1 `TBR-8` sparse event bitfield (`T × 8 × C`) + FIFO refractory carry + dyadic `OR`-mipmap (`6.39×` pruning) + 8-tick `XOR` boundary detector (`AUC = 0.9977`) map identically to binned multi-neuron spike rasters. | **LAW-5 OBSTRUCTION (Set 2):** Exact Pisano modular orbits $\pi(q)$, Sturmian `8:5` words, and `Ham(7,4)` cosets have **zero** direct biological connectome isomorphism (no forced bridge). |
| **5. Physical & Manufacturing (`OptiFab`)** | None (`0` structural mechanics / PDE / CAD operators in Set 1 or Set 2). | **CONFIRMED `N/A`** (`0` vocabulary smuggling). |
| **6. Verification, Governance & Swarm (`Aletheia` / `CS-26..28`)** | (a) Set 2's skeptical audit methodology (verifying primary timelines, catching 4 label/premise errors, minimal-recognizer reduction `926 -> 16..28`) validates Aletheia's independent dual-pass audit protocol (`Law 3`). (b) `ROT13+ROT5` cross-window self-blinding matches clean-room pre-registration. (c) `SOP-26` live OOM lesson codified: heavy CPU PyTorch probes MUST stream 1 layer at a time + chunk `lm_head` (`RssAnon < 500 MiB`) inside `systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0`! | Monitorability cannot rest on self-reported flags (EIM-1 disabled auto-review -> harness-enforced fail-closed gates mandatory). |
| **7. Historical Heritage (`Bayt al-Ḥikma` / `SOP-16`)** | (a) **Exact Bijection:** Piṅgala / Hemacandra `(1, 2)` prosody ($F_{n+1}$) $\leftrightarrow$ Hume's golden clock & `story.AB` (`F_9 = 34`); (b) **Arithmetic Dual:** `OS2-Xe` redundant-modulus CRT (`{251,253,255,256}`) $\leftrightarrow$ extended `[8,4,4]` parity bit lifting `1/7 -> 100%` detection. | **Explicit Obstructions:** (1) al-Fārābī *īqāʿāt* are 1-channel periodic cycles $\mathbb{F}_2^{\mathbb{Z}/P\mathbb{Z}}$ vs aperiodic 20-channel FIFO rasters; (2) al-Kāshī `1427 CE` `1/625` real contraction converges to a fixed point vs Hume's expanding `phi > 1` map contracting only on its Galois conjugate! |

---

## 3. Detailed `$0` CPU Stage-1 Experimental Results (`KG-335G-1..5`)

All results below are read verbatim from `kg335g_probe/KG335G_RESULTS.json` (`SHA-256: b099d5185a2b860aef69c78d9b2887d8f0bc70a9c862241b3599312a97990a43`), bit-identical across `-I -B`, `-I -O -B`, and `-I -B -W error`.

### 3.1 `KG-335G-1` — `(max, |·|)` 1-Bit Waiting-Beating Duality (`MODIFY`)
Verified `(max(x,y) - x) + (max(x,y) - y) == |x - y|` exhaustively on `[-20..20]^2`.

- **Arena 1A — Async Pipelined Speculative Rendezvous (`T = max(t_draft(K), t_verify)`, `400` cycles across 4 shifting verify regimes `[2.4, 5.8, 1.6, 4.6]`, `t_draft = 0.75 K`, $\alpha = 0.78$):**

| Controller | Throughput (`tok / unit`) | Mean Bubble `\|t_draft - t_verify\|` | Exact Oracle-`K` Match | Mean `\|K - K*\|` Error |
| :--- | :---: | :---: | :---: | :---: |
| `static_k4` | `0.788526` | `1.599442` | `0.0%` | `2.1275` |
| `mag_only_bystander` (`\|d\|` only) | `0.879602` | `0.293898` | `79.0%` | `0.3125` |
| **`signed_1bit` (`sign(t_draft - t_verify)`)** | **`0.885642`** (`+0.687%` vs mag, `+12.32%` vs static) | **`0.250749`** (**`-14.68%` bubble cut!**) | **`80.0%`** | **`0.2600`** |
| `clairvoyant_oracle` | `0.897465` | `0.166008` | `100.0%` | `0.0000` |

- **Arena 1A-NEG (Law-5 Negative Control — Serial Synchronous Speculation `T = t_draft(K) + t_verify(K)`):** Across `12` `(alpha in {0.55, 0.70, 0.85, 0.93} x v0 in {2, 4, 8})` profiles, balancing `t_draft == t_verify` wins only **`1/12`** cases against exact `astra-w6u` DP (`mean gap = -14.01%`, worst **`-48.98%`** at `alpha = 0.55, v0 = 8.0` where balance chooses `K = 12` vs optimal `K = 2`!). **Honest Law-5 boundary:** `max`-duality applies strictly to **pipelined `max`-rendezvous**, NOT serial additive decode!
- **Arena 1B — `Dory 2.0` `k=1..4` Looped State Early Stopping (`4,000` trajectories, fixed-depth accuracy `k1=45.0%, k2=70.0%, k3=84.08%, k4=95.30%`):**

| Stopping Rule (Evaluated at `k in {2, 3}`, else `4`) | Acc @ `mean_k = 2.50` | Acc @ `mean_k = 2.75` | Acc @ `mean_k = 3.00` | Min `mean_k` (Acc) |
| :--- | :---: | :---: | :---: | :---: |
| `mag_only_delta` (`\|m_i - m_{i-1}\| <= th`) | `75.13%` | `78.72%` | `81.80%` | `2.000` (`70.00%`) |
| `signed_delta_1bit` (`\|dm\| <= th` & `dm >= 0`) | `91.20%` | **`91.20%`** (**`+12.48 pp`** vs `\|dm\|`) | `91.34%` | `2.407` (`91.20%`) |
| `direct_margin` (`m_i >= th`) | `83.53%` | `87.67%` | `90.81%` | `2.000` (`70.00%`) |
| **`margin_plus_1bit_sign` (`m_i >= th` & `dm >= 0`)** | **`94.29%`** | **`95.30%`** (**`+7.63 pp`** vs margin; **`= k=4` oracle!**) | **`95.30%`** | `2.407` (`91.20%`) |

### 3.2 `KG-335G-2` — `|argmin| = 1` Boundary Uniqueness on Real `Qwen2.5-1.5B` `down_proj` (`MODIFY`)
**Real Substrate `[MEASURED-CPU: Qwen2.5-1.5B]`:** All `28` `mlp.down_proj` layers (`1536 × 8960`, `1,960` `g=128` groups), calibrated on disjoint `wikitext2_test.txt` (`2 × 128 = 256` tok, two separate article regions) and evaluated on held-out `wikitext2_val.txt` (`2 × 128 = 256` tok, `FP32 NLL = 2.354149, PPL = 10.5292`; `All-W4-unw NLL = 2.463233, PPL = 11.7427 [1.11526×]`; `All-W4-Hdiag NLL = 2.397642, PPL = 10.9972 [1.04445×, 61.43% cut]`).

- **Direct Proof of `|argmax| = 1` Zero-Slack Concentration:** Across all `1,960` groups, median `#1 / #2` channel energy ratio is **`1.571×`**; across the **Top-20 worst blowup groups**, median `#1 / #2` ratio explodes **`1,467×`** to **`2,305.385×`** (max **`60,902.15×`**), and the Top-`5%` (`98`) groups carry **`97.53%`** of total held-out quantization MSE (`98.33%` in Top-`10%`)!

| Predictor (`0` Eval Leakage — Calibrated on `WT2-test` Only) | Spearman $\rho$ (1,960 grps) | Pearson $r$ | Top-5% Eval MSE Cap | Real E2E `WT2-val` PPL (`Pin Top-5% = 98 grps`) | Excess PPL Cut (`vs All-W4-unw`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `raw_weight_mag` ($\|W_g\|_F^2$) | `+0.5102` | `+0.0622` | `22.69%` | `11.7404` (`1.1150×`) | **`0.19%`** *(blind)* |
| `weight_only_col_isolation` ($1 - \max\|\cos\|$, 0 act) | `+0.2928` | `+0.0512` | `36.81%` | — | *(weight-only weak)* |
| `weight_only_max2_ratio` ($w_{(1)}^2/w_{(2)}^2$, 0 act) | `-0.1093` | `-0.0158` | `0.14%` | `11.6865` (`1.1099×`) | **`4.63%`** *(KILLED)* |
| `pure_extremal_uniq_ratio` (scale-free `#1/#2` ONLY!) | `+0.0905` | `+0.5471` | `96.09%` | `11.2494` (`1.0684×`) | **`40.65%`** *(pure ratio!)* |
| `h_diag_energy_sum` ($\sum h_j \|w_j\|^2$) | `+0.8954` | `+0.9977` | `97.39%` | `11.1639` (`1.0603×`) | `47.69%` |
| `extremal_peak_channel` ($\max_j h_j \|w_j\|^2$) | `+0.7234` | `+0.9978` | `97.24%` | `11.1506` (`1.0590×`) | `48.79%` *(> `h_diag_energy`)* |
| `h_diag_exact_mse` ($\sum h_j \|\Delta w_j\|^2$) | `+0.9007` | `+0.9999` | `97.47%` | `11.1331` (`1.0574×`) | `50.23%` |
| **`extremal_peak_x_log_uniq`** ($\text{peak}\cdot\ln(1 + u_g)$) | `+0.6668` | `+0.9958` | `97.13%` | **`11.1310` (`1.0572×`)** | **`50.41%`** *(#1 group pin!)* |
| *(Ref)* `all_w4_hdiag` (`0%` pinned, `0` FP16 tax!) | — | — | — | **`10.9972` (`1.0445×`)** | **`61.43%`** |

- **Crucial Layer-Level Discovery (From `pin 6/28` Layers in `KG-335G-3` Batch):** On whole-layer FP32 pinning, **`pin6L_extremal_uniq_top6` (`[1, 2, 26, 5, 4, 23]`) achieves `PPL = 10.9649` (`64.09%` cut)**, beating **`pin6L_hdiag_mse_top6` (`[26, 1, 2, 27, 25, 24]`, `PPL = 11.1066`, `52.42%` cut)** by **`+11.67 pp`**! *Why?* Because raw `H_diag` MSE scales with absolute late-layer residual norm (`L24..27`), whereas **dimensionless `#1/#2` boundary uniqueness is layer-norm-invariant** and immediately detects the early-layer unique-channel bottlenecks (`L1, L2, L4, L5`) whose quantization errors compound through 22+ downstream layers! **Actionable `MODIFY` takeaway:** Do NOT use weight-only uniqueness; combine `H_diag [0.60..1.00] + 2xLS` (for zero-overhead scale calibration) WITH **scale-invariant boundary uniqueness `u_g = peak / second_peak`** whenever selecting mixed-precision FP16/W8 layers (`G1` on `CrystalSpec` & `Dory 2.0`)!

### 3.3 `KG-335G-3` — Sturmian `8:5` / Three-Distance Interleaving (`MODIFY`)
- **Homogeneous `Dory 2.0` Architectural Interleaving (`PROMOTE`):**
  Verified Entry 31's `8:5` Fibonacci Sturmian word (`cyclic_discrepancy = 1`). Auditing NVIDIA's actual `Dory 2.0` `52`-layer topology (`I`: `GGGAGGGA` [`6G, 2A`]; `R`: `GGGAGGGAGGGAGG` [`11G, 3A`]; `O`: `GGAGGGG` [`6G, 1A`]) caught an exact structural defect: **`R`'s cyclic `G`-gaps are `[3, 3, 5]` (`cyclic_discrepancy = 2`)**, opening a **`5`-GDP forgetting horizon** across every `R -> R` loop seam for `k = 2, 3, 4`! Re-phasing `R` to the cyclic Sturmian word `GGAGGGGAGGGAGG` (`[3, 4, 4]`, `cyclic_discrepancy = 1`) with `I = GGAGGGAG`, `O = GGAGGGG` (identical `14/24/14` counts, **`0` extra attention layers!**) holds `max_G == 4` strictly across ALL `k = 1..4`:

| Loop `k` (Total Mixers) | Schedule | `max_G` Horizon | Cyclic Discrepancy | Analytic Worst Forget ($\alpha=0.9$) | Rank-3 GDP Sim Worst Loss | Rank-3 GDP Sim Mean Loss |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: |
| **`k=1`** (`29`) | `dory2_actual` / `sturmian_looped` / `periodic` / `clustered` | `4 / 4 / 5 / 12` | `2 / 2 / 2 / 6` | `0.3439 / 0.3439 / 0.4095 / 0.7176` | `0.5753 / 0.5879 / 0.6145 / 0.9052` | `0.2608 / 0.2634 / 0.2637 / 0.5009` |
| **`k=2`** (`43`) | `dory2_actual` / **`sturmian_looped`** / `periodic` / `clustered` | `5` / **`4`** / `7` / `17` | `2 / 2 / 3 / 9` | `0.4095` / **`0.3439`** / `0.5217` / `0.8332` | `0.6352` / **`0.6077`** / `0.7361` / `0.9668` | `0.2669 / 0.2674 / 0.2753 / 0.5790` |
| **`k=3`** (`57`) | `dory2_actual` / **`sturmian_looped`** / `periodic` / `clustered` | `5` / **`4`** / `9` / `23` | `2 / 2 / 3 / 12` | `0.4095` / **`0.3439`** / `0.6126` / `0.9114` | `0.6548` / **`0.6218`** / `0.8192` / `0.9889` | `0.2701` / **`0.2696`** / `0.2858` / `0.6275` |
| **`k=4`** (`71`) | `dory2_actual` / **`sturmian_looped`** / `periodic` / `clustered` | `5` / **`4`** / `11` / `28` | `2 / 2 / 4 / 15` | `0.4095` / **`0.3439`** / `0.6862` / `0.9477` | `0.6718` / **`0.6330`** / `0.8810` / `0.9962` | `0.2737` / **`0.2713`** / `0.2932` / `0.6555` |

- **Law-5 Adversarial Control — Heterogeneous Real `Qwen2.5-1.5B` `W4/FP32` Layer Pinning (`KILL` Sturmian Here!):** Pinning `6/28` `down_proj` layers to FP32 on `WT2-val`: `pin6L_sturmian` (`[4,9,13,18,23,27]` -> **`11.5226`**, `18.14%` cut) and `pin6L_sturmian_inc0` (`[0,5,10,14,19,24]` -> **`11.5533`**, `15.61%` cut) are **decisively beaten** by `pin6L_clustered_back` (`11.2149`, `43.49%`), `pin6L_hdiag_mse_top6` (`11.1066`, `52.42%`), **`pin6L_extremal_uniq_top6` (`10.9649`, `64.09%`)**, and `pin6L_clustered_front` (`[0..5]` -> **`10.7973`**, `77.91%` cut)! **Rule:** Use Sturmian cyclic spacing for **homogeneous** architectural layout (`Dory`-class hybrids at pretrain design); NEVER use it for **heterogeneous** post-training precision placement!

### 3.4 `KG-335G-4` — Pisano Period $\pi(q)$ Modular Aliasing (`MODIFY`)
- **Modular Integer Recurrence Traps (`PROMOTE` guardrail):** Verified $\pi(2^m) = 3 \cdot 2^{m-1}$ for $m = 1..8$. Worst collapses in `q in [16..256]`: **`q = 199` ($\pi = 22$, `0.111×`, `0.056%` state coverage)**, **`q = 144` ($\pi = 24$, `0.167×`, `0.116%` coverage — `6×` shorter than `q`!)**, `q = 252` ($\pi = 48$), `q = 205` ($\pi = 40$), `q = 211` ($\pi = 42$). High-period moduli reach `4.0×` (`q = 25 -> 100`, `q = 30 -> 120`, `q = 125 -> 500`).
- **Law-5 `Dory 2.0` Continuous GDP Obstruction (`KILL` aliasing claim on FP32 GDP):** Across 100 random rank-3 contractive GDP steps ($\beta \in (0, 1)$, $\alpha \in [0.80, 0.99]$), `min det(A_t) = 0.00045728 > 0`, `max ||A_t||_2 = 0.988541 < 1`, and state norm decays strictly monotonically (`100/100` steps) -> **zero Pisano modular aliasing** on continuous contractive GDP.
- **Rational/Quantized-LUT `RoPE` Aliasing (`D = 64`, `L = 512`) & Golden Coprime Sparse Strides:**
  - `rational_lut_q64_pow2`: **`8` exact aliases** (first at lag `64`), `24` near-aliases (`> 0.95`), RMS `0.5564`.
  - `rational_lut_q144_pisano_grid`: **`3` exact aliases** (first at lag `144`), `10` near-aliases, RMS `0.4943`.
  - `standard_irrational_rope`: `0` exact aliases, `1` near-alias (`max = 0.9662`), RMS `0.3742`.
  - **`rational_coprime_primes` (`32` distinct primes `3..137`):** **`0` exact aliases, `0` near-aliases (`max = 0.9018`), RMS `0.1550`** (`2.41×` lower off-diagonal floor than standard irrational RoPE!).
  - **Sparse-Block Stride Sampling (`16` steps across `W in {64, 128, 144, 256, 512}`):** Golden-ratio coprime strides beat `pow2` stride-8 on **`4/5`** windows (`W = 64, 144, 256, 512`; at `W = 512`: Golden `s = 317` has max uncovered gap **`49`** & $D^* = 0.1035$ vs `pow2` `s = 8` gap **`392`** & $D^* = 0.7656$; only at `W = 128`, where `128 / 8 = 16` divides evenly into `16` steps, does stride `8` tie/edge Golden `79` on `16`-step coverage, while collapsing its full period `128 -> 16`!).

### 3.5 `KG-335G-5` — Wedding Vow `1/7` Fragility vs Coset & Zero-Hole Separation on `LPI-333b` (`PROMOTE`)
- **Exhaustive Binary Coset Certification:** `Ham(7,4)` Wedding Vow (`112 × 7 = 784` single-bit flips) gives **`112/784 = 1/7` (`14.29%`) detected** and **`672/784 = 6/7` (`85.71%`) silent dual corruption** (destroying BOTH base & context). Appending one overall parity guard bit (extended `[8,4,4]`, `112 × 8 = 896` flips) achieves **`896/896 = 100.0%` detection** and **`0` silent dual corruption** at exact `1/8` (`12.5%`) rate cost.
- **Passive Ternary Bulk (`63.27%` zero holes, `64 × 128`, `3,009` base nonzeros) + `15%` Active MCP Overlay (`1,214` ctx nonzeros):**

| Overlay Mechanism | Base Entries Corrupted | Ctx Entries Corrupted | Single-Bit Dual-Corrupt | Base Output Cross-Talk Rel-MSE | Exact Overhead / Trade-Off |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `raw_additive_clip` (`clip(W + dW, -1, 1)`) | **`991`** (`37.15%` ctx collide!) | **`223`** | High (coupled) | **`0.351743`** *(catastrophic)* | `0` metadata (breaks base!) |
| `vow_ham74_syndrome` (unprotected 7b coset) | `0` (clean) | `0` (clean) | **`85.71%` (`6/7`)** | `0` (clean) / dual-corrupt on flip | `0` metadata (spends ECC!) |
| **`lpi333b_zero_hole_mask` (`TBR-8` in `W==0`)** | **`0`** | **`0`** | **`0.00%`** | **`0.000000`** | `5.694` mask bits/ctx (`q=28.9% > 13.3%`) |
| **`orthogonal_hadamard_coset` (`H_128` `96/32` + `[8,4,4]`)** | **`0`** (`4.2e-6` fro) | **`0`** (`1.4e-6` fro) | **`0.00%`** (`100%` 1b det!) | **`0.000000`** (`fro=4.33e-6`) | `25%` Walsh modes (`0.2618` proj MSE) + `1/8` parity |

---

## 4. `SOP-22` Ranked Forward Unlocks (`U-1..U-5`, Exact-$\mathbb{Q}$ Smith `EV/cost`)

1. **`U-1` (`EV/cost = 52/1`, Immediate `$0` Local Unlock — `KG-335G-2` × `CrystalSpec v7` & `Dory 2.0` `G1`):** Add **scale-invariant boundary uniqueness `u_g = peak / second_peak`** alongside `H_diag [0.60..1.00] + 2xLS` in our `G1` layer/group mixed-precision allocator (`CrystalSpec` `Qwen3-4B` `v7` + `Dory 2.0` `KG-336A`), directly targeting the early-layer `|argmax|=1` spikes (`+11.67 pp` over `H_diag` MSE on real `Qwen2.5-1.5B` layer pinning!).
2. **`U-2` (`EV/cost = 44/1`, `KG-335G-5` × `LPI-333b` Passive Ternary + Active MCP Plane):** Build `LPI-333b` active MCP context overlays using **zero-hole `TBR-8` support masking** (for `>= 50%` zero-state ternary weights, `0%` collision & `0%` dual corruption at `5.69` mask bits/entry) or **orthogonal `FWHT` / `[8,4,4]` coset separation** (for dense weights requiring `100%` single-bit fault detection).
3. **`U-3` (`EV/cost = 38/1`, `KG-335G-1` × `Dory 2.0` `KG-336A/B`):** Fuse **`margin_plus_1bit_sign` (`m_i >= th` AND `sign(m_i - m_{i-1}) >= 0`)** with `TWCR-v1` `relu2` cross-loop `XOR` convergence as the Stage-1 per-token early-exit gate on real `Dory 2.0` `k=1..4` loops (Stage-1 synthetic lift: `+7.63 pp` over direct margin, matching `k=4` oracle at `k_bar = 2.75`), while keeping `astra-w6u` / `AdaSpark` strictly on serial speculative decoding.
4. **`U-4` (`EV/cost = 30/1`, `KG-335G-3` & `KG-335G-4` Architecture Design Primitives):** Apply **cyclic Sturmian `R`-block interleaving** (`[3, 4, 4]` eliminating `5`-GDP loop-seam gaps) to future looped hybrid designs (`Dory`-class / `Hone`), and use **coprime-prime rational LUTs** (`0` aliases, `0.155` RMS) + **Golden-ratio coprime sparse strides** (`8×` gap cut at `W=512`) for hardware-friendly RoPE/sparse-attention indexing.
5. **`U-5` (`EV/cost = 24/1`, `Foundation-0/math0` Blog & Formalization `LPI-338`):** Fold `EIM1_DUAL_SET_WHYPEEL_PURE_MATH.md` (`H4=0`, `apros 0/0`, SHA-256 `ee5713be7f29`) directly into `math0` blog post `05`, and prioritize full Lean 4 formalization of Set 2's Pisano period theorem + tribonacci `26/27` obstruction.

---

## 5. Exact 3-Mode `R4` Reproduction & Memory-Safe Receipt (`SOP-26` Guardrail)

```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
PY="$HOME/.venvs/aletheia-gpu/bin/python3"
DIR="$HOME/Projects/expedition/scratch/sprint_dec24/kg335g_probe"
SCRATCH=$(mktemp -d)
cd "$DIR" || exit 1
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 -- "$PY" -I -B probe_kg335g_dual_whypeel.py KG335G_RESULTS.json
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 -- "$PY" -I -O -B probe_kg335g_dual_whypeel.py "$SCRATCH/opt.json"
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 -- "$PY" -I -B -W error probe_kg335g_dual_whypeel.py "$SCRATCH/warn.json"
cmp KG335G_RESULTS.json "$SCRATCH/opt.json" && cmp KG335G_RESULTS.json "$SCRATCH/warn.json"
sha256sum --check SHA256SUMS
```

- **`R4` 3-Mode Result:** **`PASS`** (byte-identical across all 3 modes; `0` bare asserts; `RssAnon = 460.6–493.8 MiB`; `peak_rss_incl_mmap = 4085.3–4166.7 MiB < 6 GiB`; `oom_kill = 0`).
- `probe_kg335g_dual_whypeel.py`: `109022f2921d6ec9ab04c0c06b4ceefe93f3497ded43267737691aece09d2370`
- `KG335G_RESULTS.json`: `b099d5185a2b860aef69c78d9b2887d8f0bc70a9c862241b3599312a97990a43`
- `interpose_set2.json`: `b195ebafb495f4d90f4a88d68dcbfca5caff0ad065218dd94a009825bb4bd7fb`
- `EIM1_DUAL_SET_WHYPEEL_PURE_MATH.md`: `ee5713be7f29627bba1972678a4403966d65b658f1207e80bd3cea8280f77e05` (`H4=0`, `apros 0/0`, `audit-check PASS`)

# `EXP-SILIQWEN4-PLE-OPT`: Optimizing `Qwen/Qwen4-35B-A3B`'s `38.15 GiB` Per-Layer Embedding (`PLE`) Lookup Table for `B2 Pro + PLE-Opt`

- **Date (UTC):** `2026-12-05`
- **Track / Preregistration (`SOP-12`):** `EXP-SILIQWEN4-PLE-OPT`
  - Parent Preregistration: `scratch/PREREG_QWEN4_PLE_OPT.json` (`sha256: 88e3a159abd0eabb6ccbda45185ff856d2a746e177f91d32d79117d3f4e6fc55`)
  - Amendment 1 (Pre-Final Bugfix & MXFP8 Discovery): `scratch/PREREG_QWEN4_PLE_OPT_AMENDMENT1.json` (`sha256: d3fa9afe7d6f5d6a7212bb419f8baed8ae10d15b7bd09848a6c155085e251b6d`)
- **Executable Oracle & 15-Seed Benchmark:** `scratch/probe_qwen4_ple_opt.py` (`sha256: 906ea381e5602445ea375dac430e52f0cdc4563908b08c7ab728f2f4ac35a9e8`)
  - Canonical Results JSON: `scratch/qwen4_ple_opt_results.json` (`sha256: 6fc3aa9e241339185da0b788d2636e6ee8618e29b6ed6706f1a54ad66e47acbd`, `payload_sha256: 209d0a549d72bf00a471e94222813ed85ce7a9bcade373288deac88a28afd235`)
  - `3x -I` Bit-Exact Parity (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS** (`100%` byte-identical on both full run & `--self-test` `c4ed1d9adf4a355a...`, `10/10` R5 negative controls PASS, `0` bare `assert`s, `PYCACHE=0`)
- **Guardrails:** Strict CPU-only (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0` locally, `PYTHONDONTWRITEBYTECODE=1`, hard `H4` zero-Claude rule, strict zero-peeking (`0..4` primary selection ONLY -> `10..14` held-out blind & `20..24` fresh blind), `$0.00` cloud spend.

---

## 0. Executive Summary & First-Principles `CS-04` Discovery

The PI's hypothesis — *"the qwen4 lookup table seems inefficient and likely is a good optimization target"* — is **strongly confirmed**, and inspecting the real upstream `Qwen/Qwen4-35B-A3B` architecture uncovers **even deeper structural inefficiencies** than a generic per-layer table assumption:

1. **Critical `CS-04` Real-Architecture Correction (`OWN_TERMS_FIRST`):**
   - `Qwen/Qwen4-35B-A3B` (`56,823,261,843` params, `113.65 GB` raw) does **NOT** have a Gemma-4-style `40`-layer unigram table `[40, V, d]`.
   - Instead, its `38.1478 GiB` (`40,960,917,504 B`, **`36.042%` of the entire model!**) PLE table resides exclusively at **Layer 1 (`ple_layer_ids = [2]` 1-based)** as a **16-head SplitMix64 prime-hashed n-gram embedding table** (`8` bigram + `8` trigram heads × `~10M` prime rows × `128` dims = `160,003,584` rows stored across `128` shards of `[1,250,028, 128]` BF16, plus `9` GPU overhead tensors). Notably, upstream `Qwen/Qwen4-35B-A3B-FP8` explicitly targets `ple.ple_embedding.ngram_embedding` in `modules_to_convert`.
2. **Exact `CS-06` Obstruction Proved (Prime-Hash Cross-Head Misalignment):**
   - All `120/120` pairs among Qwen4's `16` prime head moduli (`10,000,019` .. `10,000,339`) satisfy $\gcd(p_i, p_j) = 1$. By CRT, raw bucket index `i` in head `h_1` and head `h_2` align only once per `p_i p_j > 10^{14}` hashes — **formally disqualifying naive cross-head SVD on raw shards**. Valid low-rank compression acts along **(a) within-head `d=128` canonical space** (folded directly into `key_proj`/`value_proj` with `0` extra runtime GEMM) and **(b) N-Gram-Major hot-cache `[K, 8, 128]`** where all 8 heads are aligned on the identical bigram/trigram.
3. **Closed-Form Optimal `GL(128)^{16}` Whitening (`262,144` DOFs, `Δf₀ = 0.0`, Zero Runtime FWHT) + Blueprint Bug Catch (`MXFP8` PLE-Proj):**
   - Minimizing $\operatorname{Tr}(M^\top \Sigma_h M)\operatorname{Tr}(M^{-1} G_h M^{-\top})$ over $M \in \mathrm{GL}(128)$ has the exact Cauchy–Schwarz / Kempf–Ness global optimum $M_h^* = \Sigma_h^{-1/2} Q_h \operatorname{diag}(\mu_j^{1/4}) H_{128}$, with **exact pre-quant invariance `max |Δf₀| = 0.0 < 1e-13`** across all `15/15` seeds.
   - **Critical Blueprint Catch:** Folding $M_h^{-1}$ (`\kappa \in [4, 16]`) into `4.125 bpw`-quantized `key_proj`/`value_proj` destroys over half of `GL(128)`'s gain (`0.1045` vs `0.0341` MSE in Regime A; `0.1116` vs `0.0665` in Regime B). Protecting `ple_overhead_mat` (`20,971,520` params = `0.04%` of Qwen4) at **`MXFP8 8.25 bpw`** (matching `moe_router` & `qsa_indexer_mat`) costs just **`+10.31 MiB` VRAM** and unlocks **`12×–45×` KL cut at `4.125 bpw`** and **`4.4×–11.6×` KL cut at `2.125 bpw`** (`5/5` blind wins in both regimes!).
4. **Updated `B2 Pro + PLE-Opt` Exact Integer KPIs (Dramatic Host RAM & Disk Reduction Inside 8 GiB VRAM):**
   - **Conservative Regime B (Full-Rank Fallback — ZERO Low-Rank Assumption!):** Cuts `B2 Pro` Host RAM from **`12.5646 GiB → 6.6741 GiB` (`-5.8906 GiB`, `-46.88%`!)**, cuts total model disk from **`19.4269 GiB → 13.6303 GiB` (`-29.84%`)**, adds an **`85.88 MiB`** N-Gram-Major + unigram on-GPU hot cache (`64K` bi + `64K` tri + `16K` `embed_tokens`) + `+10.31 MiB` `MXFP8` PLE-proj while staying at **`7.5519 GiB` @ `32K` (`+458.8 MiB` free)** and **`7.7668 GiB` @ `64K` (`+238.8 MiB` free)**!
   - **Regime A (Folded Rank-64 if live Brev confirms $\eta_{0.5} \ge 0.980$):** Cuts `B2 Pro` Host RAM to **`4.7205 GiB` (`-62.43%`!)**, total disk to **`11.6344 GiB` (`-40.11%`)**, with **`+282.1 MiB` free VRAM @ `64K`**!
5. **Honest 15-Seed Zero-Peeking Verdict (`6/7` Kill Gates PASS + Exact `P2` Phase Boundary):**
   - `KG_PLE_ANATOMY`, `KG_LATTICE_BITEXACT` (`0.0` rt-err on `D4/4D4*` 6b, `D4/4D4` 8b, `E8/16E8` 32b; exact `D³=0`), `KG_P1_GAUGE_INVARIANCE_AND_GAIN`, `KG_P3_ZIPF_TIER_WIN`, `KG_P4_ADAPTIVE_HYBRID_APEX` (`10/10` perfect blind Regime-A & Regime-B routing!), and `KG_B2_PRO_PLE_OPT_KPI` **ALL PASS**.
   - `KG_P2_HONEST_REGIME_SPLIT` is reported **honestly as `false`** (zero post-hoc editing!) because channel outliers (`3–5×`) concentrated Regime B's output-weighted spectrum to $\eta_{0.5} = 0.955$, allowing fixed rank-32 `P2` (`2.062 bpw`, `mse=0.056`) to edge uniform `P1 2-bit` (`2.125 bpw`, `mse=0.067`) — **while `P4` full-rank fallback STILL beat `P2` on `10/10` blind seeds (`1.859 bpw`, `mse=0.035`, `-37%` KL at `-10%` lower `bpw`!)**, giving an exact analytical live Brev threshold $\eta_{0.5}^* = 0.980$.

---

## 1. Exact Integer Anatomy of `Qwen/Qwen4-35B-A3B`'s `38.15 GiB` PLE Table

Verified in pure `int`/`fractions.Fraction` arithmetic (`WEIGHTS=0`) directly from `scratch/qwen4_meta/{config.json, tensor_shapes_exact.json, qwen4_fp8_config.json}` and `scratch/qwen4_8gb_budget_verified.json`:

### 1.1 Complete `137`-Tensor PLE Inventory (`20,501,487,651` Params, `41,002,975,512 B`)

| Tensor Name / Group | Count | Dtype | Exact Shape | Exact Params | Exact Raw Bytes | Placement (`B2 Pro + PLE-Opt`) |
| :--- | ---: | :---: | :--- | ---: | ---: | :--- |
| `layers.1.ple.ple_embedding.ngram_embedding.shard_{0..127}.weight` | `128` | `BF16` | `[1250028, 128]` each | `20,480,458,752` | `40,960,917,504` (`38.1478 GiB`) | Host RAM (Zipf `E8`/`D4`/`D4*`) + Tier-0 GPU Hot Cache |
| `layers.1.ple.key_proj.weight` | `1` | `BF16` | `[8192, 2048]` | `16,777,216` | `33,554,432` (`32.00 MiB`) | **GPU VRAM `MXFP8 8.25 bpw`** (absorbs $M_h^{-1}$) |
| `layers.1.ple.value_proj.weight` | `1` | `BF16` | `[2048, 2048]` | `4,194,304` | `8,388,608` (`8.00 MiB`) | **GPU VRAM `MXFP8 8.25 bpw`** (absorbs $M_h^{-1}$) |
| `layers.1.ple.conv1d.weight` | `1` | `BF16` | `[8192, 1, 4]` | `32,768` | `65,536` (`64 KiB`) | GPU VRAM `FP32` exact (`groups=8192, dilation=3`) |
| `layers.1.ple.norm_{key,query,conv}.weight` | `3` | `BF16` | `[8192]` each | `24,576` | `49,152` (`48 KiB`) | GPU VRAM `FP32` exact (`group_size=2048`) |
| `layers.1.ple.ple_embedding.{layer_multipliers, ngram_heads_offsets, ngram_heads_vocab_sizes}` | `3` | `I64` | `[3]`, `[16]`, `[16]` | `35` | `280` | GPU VRAM `I64` exact |
| **Total PLE Group (`layer_idx=1` / 1-based `[2]`)** | **`137`** | — | — | **`20,501,487,651`** | **`41,002,975,512`** (`38.1870 GiB`) | **`36.042%`** table share of `56,823,261,843` total params |

- **Exact 16 Prime Head Sizes (`ngram_size=3`, `heads_per_ngram=8`, `ngram_vocab_size_base=10,000,000`):**
  - Bigram heads `h=0..7`: `[10000019, 10000079, 10000103, 10000121, 10000139, 10000141, 10000169, 10000189]`
  - Trigram heads `h=8..15`: `[10000223, 10000229, 10000247, 10000253, 10000261, 10000271, 10000303, 10000339]`
  - Exact sum = `160,003,086` rows; padded (`make_ngram_vocab_size_divisible_by = 512`) to exact **`160,003,584 = 128 × 1,250,028`** rows (**`498` dead padding rows** = `63,744` dead params = `127,488 B` never indexed!).
- **Exact Non-Abelian Gauge Group $G_{\text{PLE}} = \mathrm{GL}(128)^{16}$ (`262,144` Continuous DOFs):**
  - For any $M_h \in \mathrm{GL}(128)$ ($h = 0\dots 15$), setting $E'_h = E_h M_h$, $W'_{\text{key},h} = W_{\text{key},h} M_h^{-\top}$, $W'_{\text{val},h} = W_{\text{val},h} M_h^{-\top}$ leaves both `key_proj(e)` and `value_proj(e)` **identically invariant (`Δf₀ = 0`, zero runtime FWHT!)**.
  - Plus `4` asymptotically exact $(\mathbb{R}_{>0})^4$ stream-scale DOFs on `key_proj` before `norm_key`.

### 1.2 Memory-Access Layout Inefficiency Proof (Exact `Fraction`)

In Qwen4's stock **Head-Major `[16, ~10M, 128]`** (`128`-shard) layout, each token hashes `mixed_2` across `8` bigram primes and `mixed_3` across `8` trigram primes, hitting **`16` scattered random 4KB pages separated by `>= 2.38 GiB` (BF16) / `>= 614.7 MiB` (`4.125 bpw`)**. By contrast, materializing frequent bigrams and trigrams in **N-Gram-Major `[K_bi, 8, 128]` + `[K_tri, 8, 128]`** contiguous rows collapses `8` random page misses per n-gram order into **`1` contiguous burst** (`8.00×` TLB/page cut, `0` modulo ops). For architectural completeness, we also contrast a Gemma-4-style `40`-layer `[40, V, 128]` table vs **Token-Major `[V, 40, 128]`**:

| Codec / Precision | `128`-d Row (`B`) | Qwen4 `16`-Head Useful (`B`) | Stock Head-Major Pages (`4KB`) | Stock Page Over-Fetch (`×`) | N-Gram-Major Pages (`4KB`) | N-Gram-Major TLB Cut (`×`) | Contrast `40L` Layer vs Token-Major Pages (`TLB Cut`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `BF16` (`16.0 bpw`) | `256` | `4,096` | `16` (`64 KiB`) | `16.00×` (`16/1`) | `2` (`8 KiB`) | **`8.00×`** | `40 → 3` (`13.33×`) |
| `INT8` (`8.25 bpw`) | `132` | `2,112` | `16` (`64 KiB`) | `31.03×` (`1024/33`) | `2` (`8 KiB`) | **`8.00×`** | `40 → 2` (`20.00×`) |
| **`E₈+H128` (`4.125 bpw`)** | **`66`** | **`1,056`** | **`16` (`64 KiB`)** | **`62.06×` (`2048/33`)** | **`2` (`8 KiB`)** | **`8.00×`** | **`40 → 1` (`40.00×`)** |
| **`D₄/4D₄` (`2.125 bpw`)** | **`34`** | **`544`** | **`16` (`64 KiB`)** | **`120.47×` (`2048/17`)** | **`2` (`8 KiB`)** | **`8.00×`** | **`40 → 1` (`40.00×`)** |
| **`D₄/4D₄*` (`1.5625 bpw`)** | **`25`** | **`400`** | **`16` (`64 KiB`)** | **`163.84×` (`4096/25`)** | **`2` (`8 KiB`)** | **`8.00×`** | **`40 → 1` (`40.00×`)** |

### 1.3 Exact On-GPU Hot-Cache Math (Honest Unigram vs Hashed N-Gram Distinction!)

| Cache Scope | Cached Entries | `BF16` (`MiB`) | `INT8` (`MiB`) | **`E₈ 4.125 bpw` (`MiB`)** | **`D₄ 2.125 bpw` (`MiB`)** | Expected Static Zipf Hit Rate (Honest Scope) |
| :--- | :--- | ---: | ---: | ---: | ---: | :--- |
| **`embed_tokens` Unigram** (`[K, 2048]`) | Top-`8K` (`3.30%` of `248,320`) | `32.00` | `16.50` | **`8.25`** | `4.25` | **`79.7% – 94.5%`** ($\alpha \in [1.05, 1.25]$) |
| **`embed_tokens` Unigram** (`[K, 2048]`) | **Top-`16K`** (`6.60%`) | `64.00` | `33.00` | **`16.50`** (`+0.38` idx) | `8.50` | **`84.1% – 96.1%`** (`91.6%` @ $\alpha=1.15$; **ZERO PCIe on hits!**) |
| **`embed_tokens` Unigram** (`[K, 2048]`) | Top-`32K` (`13.20%`) | `128.00` | `66.00` | **`33.00`** | `17.00` | **`88.4% – 97.3%`** (`94.1%` @ $\alpha=1.15$) |
| **Qwen4 Real Hot N-Gram** (`[K, 8, 128]` bi + `[K, 8, 128]` tri + `2×` uint64 hash idx) | `16K` bi + `16K` tri | `64.75` | `33.75` | **`17.25`** (`0.75` idx) | `9.25` | Heavier tail than unigrams: `~40–60%` bi / `~18–35%` tri static |
| **Qwen4 Real Hot N-Gram** *(B2 Pro + PLE-Opt default)* | **`64K` bi + `64K` tri** | `259.00` | `135.00` | **`69.00`** (`3.00` idx) | `37.00` | **`~55–75%` bi / `~28–48%` tri static** (`>80%` w/ session LRU!) |
| **Qwen4 Real Hot N-Gram** *(High-hit option)* | `128K` bi + `128K` tri | `518.00` | `270.00` | **`138.00`** (`6.00` idx) | `74.00` | **`~65–82%` bi / `~35–55%` tri static** (`>85%` w/ session LRU!) |
| **Contrast `40L` Token-Major** (`[K, 40, 128]`) | Top-`16K` / `32K` tokens | `160.0` / `320.0` | `82.5` / `165.0` | **`41.25` / `82.50`** | `21.25` / `42.50` | **`91.6% / 94.1%`** ($\alpha=1.15$; `<100 MiB` VRAM!) |

> **Honest `Law 4` PCIe Nuance:** On unigram lookups (`embed_tokens` or `40L` Token-Major PLE), Top-`16K`/`32K` eliminates **`91.6%–97.3%`** of PCIe traffic in `16.9–82.5 MiB` VRAM. On Qwen4's **real bigram/trigram hashed PLE**, n-gram tails are inherently heavier than unigram tails: a **`69.00 MiB` (`64K` bi + `64K` tri @ `4.125 bpw`) + `16.88 MiB` (`16K` `embed_tokens`) = `85.88 MiB`** Tier-0 GPU cache eliminates **`>91%` of `embed_tokens` PCIe bytes**, **`~55–75%` of static bigram PCIe bytes**, and **`~28–48%` of static trigram PCIe bytes** (`~68–84%` combined static lookup PCIe cut, climbing to `>85–90%` in repetitive code/long-context sessions when `16K` slots are reserved as a dynamic session LRU!).

---

## 2. Exact `D³ = 0` Lattice Oracle & `GL(d)` Optimal Whitening Theory

1. **Pure `int`/`Fraction` `D³ = 0` & Bit-Exact Quotient Proofs (`verify_exact_lattice_d3_and_quotients()`):**
   - `D₄` minimal shell (`24` roots, `|W(F₄)| = 1,152`): `max |∑ v_i v_j v_k| = 0`, exact `S³` 5-design (`E[u_i^4] = 1/8`, `E[u_i^2 u_j^2] = 1/24`).
   - `E₈` minimal shell (`240` roots): `max |∑ v_i v_j v_k| = 0`.
   - Negative control: Asymmetric `Z¹ INT4 [-8, 7]` exact cubic sum = **`-512 != 0`**.
   - **Bit-exact LUT-free `1.500 bpw` `D₄ / 4 D₄*` codec (`6` bits / `4D`, `64` cosets):** Reducing $c \in D_4$ mod $(4\mathbb{Z})^4$ and canonicalizing mod $(2,2,2,2)$ via `r ^= 2` whenever $r_0 \ge 2$ yields an exact bijection with `idx ∈ {0..63}` (`1 + 2 + 2 + 1 = 6` bits; `r_3` LSB forced by $D_4$ parity), decoded in 6 integer ops + 4 scalar roundings (`decode_d4star`) using Besicovitch prime-$\sqrt{p}$ tie-breaking dither (`0` Voronoi facet ties; `max_rt_err == 0.0` across all 15 seeds!).
   - **Bit-exact `2.000 bpw` `D₄ / 4 D₄` (`8` bits / `4D`, `256` cosets)** and **`4.000 bpw` `E₈ / 16 E₈` (`32` bits / `8D`)**: both verified `max_rt_err == 0.0` across all 15 seeds!
2. **Closed-Form `GL(d)` Optimal Whitening Theorem:**
   For head $h$ with calibration-estimated embedding covariance $\Sigma_h = \mathbb{E}_{\text{cal}}[e_h e_h^\top] \succ 0$ and balanced downstream sensitivity metric $G_h = \frac{1}{2} \widehat{W_{\text{key},h}^\top W_{\text{key},h}} + \frac{1}{2} \widehat{W_{\text{val},h}^\top W_{\text{val},h}} \succ 0$, let $\Sigma_h^{1/2} G_h \Sigma_h^{1/2} = Q_h \operatorname{diag}(\mu_1, \dots, \mu_d) Q_h^\top$. By von Neumann's trace inequality and Cauchy–Schwarz, over all $M \in \mathrm{GL}(d)$:
   $$\min_{M \in \mathrm{GL}(d)} \operatorname{Tr}(M^\top \Sigma_h M)\,\operatorname{Tr}(M^{-1} G_h M^{-\top}) = \left(\sum_{j=1}^d \sqrt{\mu_j}\right)^2$$
   achieved at $M_h^* = \Sigma_h^{-1/2} Q_h \operatorname{diag}(\mu_j^{1/4}) H_d$, where $H_d$ equalizes every diagonal variance coordinate for isotropic `D₄`/`E₈` lattice packing with **zero runtime FWHT cost**. Simultaneously, the same canonical eigenvalues $\mu_j$ define the exact output-weighted low-rank concentration statistic $\eta_{0.5} = \frac{\sum_{j=1}^{d/2} \mu_j}{\sum_{j=1}^{d} \mu_j}$ gating Regime A vs Regime B!

---

## 3. Live `$0` CPU 15-Seed Zero-Peeking Benchmark (`P0..P4`, Regime A & Regime B)

- **Experimental Setup:** Exact `Qwen4ExpTextPLELayer` forward pass (`modeling_qwen4_exp.py:1258-1271`, `H=4` heads × `d_head=64`, `V_h=1,024`, `4`-stream `GroupRMSNorm`, signed-sqrt dot-product sigmoid gate, causal dilated `conv1d` `k=4, dilation=3`, `SiLU`, downstream `64`-class readout logits). Strictly disjoint `cal_tokens=4,096` (tier ranking & $\Sigma_h$) vs `eval_tokens=2,048` (Zipf $\alpha=1.15$, all metrics).
- **Hyperparameters Selected STRICTLY on Primary Seeds `0..4` ONLY (Frozen Verbatim for `10..14` & `20..24`):**
  - `scale_e8 = 0.30`, `scale_d4_2b = 0.85`, `scale_d4_1p5b = 1.15`, `clip_z1_4b = 3.6`, `clip_z1_2b = 1.8` (steelmanned per-codec optimal scales!)
  - `gamma_gl = 0.75`, `kappa_max = 16.0`, `p2_rank = 32`, `tau_svd = 0.982058` (exact midpoint of primary Regime A min `0.998702` & primary Regime B max `0.965414`)
- **Universal Exactness Invariants Across ALL `15` Seeds × `2` Regimes:**
  - Pre-quant `GL(d)^H` functional invariance: **`max |Δf₀| = 0.00e+00 < 1e-13`** (`15/15` seeds!)
  - Bit-exact lattice encode/decode round-trip error: **`max_rt_err = 0.0`** across `D₄/4D₄*`, `D₄/4D₄`, `E₈/16E₈` (`15/15` seeds!)
  - `P4` automatic Regime-A vs Regime-B blind routing accuracy: **`10/10` (`100%`) Regime A** and **`10/10` (`100%`) Regime B**!

### 3.1 Regime A — Low-Rank Correlated PLE (`r_true = 16/64`, Blind `eta_half = 0.9990 / 0.9991`, `eff_rank = 5.94 / 5.81`)

| Operator | Eff. `bpw` | Held-Out Blind (`10..14`) PLE `relMSE` / Logit `KL` / `Top-1` | Fresh Blind (`20..24`) PLE `relMSE` / Logit `KL` / `Top-1` | GPU Hit Rate | Blind Verdict vs `P0` |
| :--- | ---: | :--- | :--- | ---: | :--- |
| **`P0` Naive `INT8`** *(upper ref)* | `8.125` | `0.00018` / `0.000008` / `99.28%` | `0.00017` / `0.000008` / `99.35%` | `0.0%` | Reference (`19.07 GiB` PLE) |
| **`P0` Naive `Z¹` 4-bit** | `4.125` | `0.05461` / `0.002678` / `89.35%` | `0.06144` / `0.003120` / `88.62%` | `0.0%` | Baseline 4-bit |
| **`P0` Naive `Z¹` 2-bit** *(sym)* | `2.125` | `0.39816` / `0.019513` / `72.09%` | `0.39973` / `0.020270` / `71.82%` | `0.0%` | Baseline 2-bit |
| **`P1` `GL(d)` + `E₈` 4-bit** | `4.125` | **`0.00139` / `0.000068` / `98.24%`** | **`0.00139` / `0.000070` / `98.36%`** | `0.0%` | **PASS `10/10` (`39–45×` lower KL!)** |
| **`P1` `GL(d)` + `D₄` 2-bit** | `2.125` | **`0.03412` / `0.001686` / `91.33%`** | **`0.03592` / `0.001798` / `91.33%`** | `0.0%` | **PASS `10/10` (`11.3–11.6×` lower KL!)** |
| *`P1-ablation` (`4.125b` PLE-proj!)* | `2.125` | *`0.10446` / `0.005220` / `84.98%`* | *`0.10848` / `0.005451` / `85.31%`* | `0.0%` | *Proves `+10.31 MiB` MXFP8 proj = `3.0×` better!* |
| **`P2` Fixed Low-Rank SVD (`r=32`)** | `2.062` | **`0.00345` / `0.000168` / `96.90%`** | **`0.00317` / `0.000157` / `97.31%`** | `0.0%` | **PASS `10/10` (`116–129×` lower KL vs `P0 2b`)** |
| **`P3` Zipf 3-Tier `E₈/D₄/D₄*`** | `1.859` | **`0.04845` / `0.002347` / `90.26%`** | **`0.04450` / `0.002221` / `90.65%`** | **`74.7%`** | **PASS `10/10` (`8.3–9.1×` lower KL, `<2.125 bpw`)** |
| **`P4` `B2 Pro + PLE-Opt` Hybrid** | **`0.945`** | **`0.02394` / `0.001177` / `92.84%`** | **`0.02326` / `0.001153` / `93.24%`** | **`74.7%`** | **PASS `10/10` (`16.6–17.6×` lower KL @ `0.945 bpw`!)** |

### 3.2 Regime B — High-Rank Uncorrelated Adversarial PLE (`r_true = 64/64`, Blind `eta_half = 0.9554 / 0.9546`, `eff_rank = 13.43 / 13.73`)

| Operator | Eff. `bpw` | Held-Out Blind (`10..14`) PLE `relMSE` / Logit `KL` / `Top-1` | Fresh Blind (`20..24`) PLE `relMSE` / Logit `KL` / `Top-1` | GPU Hit Rate | Blind Verdict vs `P0` / `P2` / `P3` |
| :--- | ---: | :--- | :--- | ---: | :--- |
| **`P0` Naive `INT8`** *(upper ref)* | `8.125` | `0.00015` / `0.000006` / `99.47%` | `0.00014` / `0.000006` / `99.48%` | `0.0%` | Reference (`19.07 GiB` PLE) |
| **`P0` Naive `Z¹` 4-bit** | `4.125` | `0.04377` / `0.001931` / `90.86%` | `0.04395` / `0.002010` / `90.33%` | `0.0%` | Baseline 4-bit |
| **`P0` Naive `Z¹` 2-bit** *(sym)* | `2.125` | `0.29280` / `0.012987` / `76.34%` | `0.29868` / `0.013634` / `75.86%` | `0.0%` | Baseline 2-bit |
| **`P1` `GL(d)` + `E₈` 4-bit** | `4.125` | **`0.00356` / `0.000160` / `97.17%`** | **`0.00368` / `0.000168` / `97.16%`** | `0.0%` | **PASS `10/10` (`12.0×` lower KL!)** |
| **`P1` `GL(d)` + `D₄` 2-bit** | `2.125` | **`0.06652` / `0.002961` / `88.69%`** | **`0.06703` / `0.003049` / `88.49%`** | `0.0%` | **PASS `10/10` (`4.4–4.5×` lower KL!)** |
| *`P1-ablation` (`4.125b` PLE-proj!)* | `2.125` | *`0.11163` / `0.004972` / `85.22%`* | *`0.10957` / `0.004924` / `84.54%`* | `0.0%` | *Proves `+10.31 MiB` MXFP8 proj = `1.66×` better!* |
| **`P2` Fixed Low-Rank SVD (`r=32`)** | `2.062` | `0.05569` / `0.002467` / `89.49%` | `0.05729` / `0.002609` / `89.36%` | `0.0%` | **HONEST NUANCE:** Degrades `16×` vs Regime A (`0.0034→0.056`); loses **`10/10` to `P4` & `P3`**, edges `P1 2b` via `eta_half=0.955` |
| **`P3` Zipf 3-Tier `E₈/D₄/D₄*`** | `1.859` | **`0.04575` / `0.002023` / `91.15%`** | **`0.04744` / `0.002161` / `90.20%`** | **`74.6%` / `74.2%`** | **PASS `10/10` (`6.3–6.4×` lower KL, beats `P2`!)** |
| **`P4` `B2 Pro + PLE-Opt` Hybrid** | **`1.859`** | **`0.03500` / `0.001553` / `91.86%`** | **`0.03608` / `0.001637` / `91.61%`** | **`74.6%` / `74.2%`** | **PASS `10/10` (Auto-fallback! Beats `P0 4b`, `P0 2b`, `P2`, `P3` ALL `10/10`!)** |

### 3.3 Preregistered Kill-Gate Ledger & Honest `P2` Phase-Boundary Analysis

| Kill Gate | Status | Blind Evidence (`10..14` & `20..24`) |
| :--- | :---: | :--- |
| `KG_PLE_ANATOMY` | **PASS** | `137/137` tensors, `16` primes, `160,003,584` rows, `262,144` `GL(128)^16` DOFs, `12.5646 GiB` `B2 Pro` exact match |
| `KG_LATTICE_BITEXACT` | **PASS** | `max_rt_err == 0.0` on `D₄/4D₄*` (`6b`), `D₄/4D₄` (`8b`), `E₈/16E₈` (`32b`); exact `D³=0` vs `-512` `Z¹ INT4` |
| `KG_P1_GAUGE_INVARIANCE_AND_GAIN` | **PASS** | `max |Δf₀| = 0.0 < 1e-13` (`15/15`); `P1 4b` & `P1 2b` beat `P0` `5/5` on BOTH blind splits in BOTH regimes |
| `KG_P2_HONEST_REGIME_SPLIT` | **`FALSE` (Honest Phase Boundary)** | `P2` degrades `16×` from Regime A (`0.0034`) to Regime B (`0.056`) and **loses `10/10` to `P4` (`0.035`) & `P3` (`0.046`)**, yet edges uniform `P1 2b` (`0.067`) because `3–5×` outlier channels push Regime B's `eta_half` to `0.955` (`1 - eta_half = 0.045 < 0.067`). Whenever live `eta_half < 0.943` (flat isotropic high-rank), `P2` loses even to uniform `P1 2b`; whenever `eta_half < 0.980`, `P4` full-rank strictly dominates `P2`! |
| `KG_P3_ZIPF_TIER_WIN` | **PASS** | `1.859 bpw < 2.125 bpw`; beats `P0 2b` `5/5` on BOTH blind splits in BOTH regimes; `74.2%–74.7%` GPU cache hit |
| `KG_P4_ADAPTIVE_HYBRID_APEX` | **PASS** | `10/10` exact Regime-A routing (`0.945 bpw`) + `10/10` exact Regime-B fallback (`1.859 bpw`); beats `P0 2b` `20/20`, beats `P2` & `P3` `10/10` in Regime B! |
| `KG_B2_PRO_PLE_OPT_KPI` | **PASS** | Host RAM `12.5646 → 6.6741 GiB` (Regime B) / `4.7205 GiB` (Regime A); VRAM @ `64K` `<= 7.77 GiB` (`+238.8 MiB` free); Disk `-29.84%` / `-40.11%` |

---

## 4. Updated `B2 Pro + PLE-Opt` Exact Integer KPIs & Pluggable Indirection Format (`#6388`)

### 4.1 Exact Integer Memory & Disk Upgrade Matrix (100% Parity with `qwen4_8gb_budget_verified.json`)

| SKU Configuration | PLE Host RAM (`GiB` / `bpw`) | **Total Host RAM (`GiB` / Cut)** | GPU Weights (`GiB`) | VRAM @ `32K` (`GiB` / Free `MiB`) | VRAM @ `64K` (`GiB` / Free `MiB`) | **Total Disk (`GiB` / Cut)** | Fits `16 GiB` Laptop RAM? |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| **`B2 Pro` Baseline** *(Uniform `4.125 bpw` PLE)* | `9.8350` (`4.1250`) | **`12.5646`** (`0.0%`) | `6.8623` | `7.4580` (`+555.0`) | `7.6729` (`+335.0`) | **`19.4269`** (`0.0%`) | Tight (`3.4G` OS) |
| **`B2 Pro + PLE-Opt` Regime B** *(Full-Rank `GL(128)^16` + `MXFP8` PLE-Proj + Zipf `1%/9%/90% E8/D4/D4*` + `85.88 MiB` GPU Hot Cache)* | **`3.9444`** (`1.6544`) | **`6.6741`** (**`-46.88%`**) | **`6.9562`** | **`7.5519`** (`+458.8`) | **`7.7668`** (`+238.8`) | **`13.6303`** (**`-29.84%`**) | **YES (`+9.3G` OS!)** |
| **`B2 Pro + PLE-Opt` Safe-2b** *(Full-Rank `10%/90% E8/D4` cold floor + `85.88 MiB` GPU Cache)* | `5.5620` (`2.3328`) | **`8.2916`** (`-34.01%`) | `6.9562` | `7.5519` (`+458.8`) | `7.7668` (`+238.8`) | **`15.2479`** (`-21.51%`) | **YES (`+7.7G` OS!)** |
| **`B2 Pro + PLE-Opt` Regime A** *(Folded `r=64` SVD + `GL(64)^16` + `MXFP8` PLE-Proj + Zipf `E8/D4/D4*` + `52.88 MiB` GPU Cache)* | **`1.9908`** (`0.8350`) | **`4.7205`** (**`-62.43%`**) | **`6.9139`** | **`7.5097`** (`+502.1`) | **`7.7245`** (`+282.1`) | **`11.6344`** (**`-40.11%`**) | **YES (even `8G` RAM!)** |
| **`B1 Pure + PLE-Opt` Regime B** *(100%-GPU MoE + Full-Rank Zipf PLE, `0` extra GPU VRAM)* | `3.9444` (`1.6544`) | **`4.4329`** (`-57.06%`) | `6.9941` | `7.5899` (`+420.0`) | `7.8047` (`+200.0`) | **`11.4270`** (`-34.01%`) | **YES (`+11.6G` OS!)** |

### 4.2 `.slqw v4` PLE-Opt Container & `Bayt al-Hikma` / `TokenPage` / `NullModem` Indirection Hook (`#6388`)

To maintain full forward compatibility with sibling track `qwen4-tokgroup` (conceptual/cross-lingual `Bayt al-Hikma` centroid-residual coding + `TokenPage` page-locality + `NullModem` residual slots), the `.slqw v4` PLE-Opt sidecar header exposes a **pluggable 64-bit descriptor indirection ABI**:

```text
PLEOptHeaderV4 (128 B aligned, CRC-32 + SHA-256 verified pre-load):
  magic              : "SLQW4PLE" (8 B)
  ple_mode           : enum {0=FULLRANK_GL_ZIPF, 1=LOWRANK_GL_ZIPF, 2=CENTROID_RESIDUAL_TOKENPAGE}
  active_head_dim    : uint16 (128 for Regime B, 64 for Regime A)
  ple_proj_dtype     : uint8  (MXFP8_8P25BPW required whenever gl_whitened == 1!)
  indirection_flags  : bit0=HAS_GPU_NGRAM_HOT_CACHE, bit1=HAS_TOKENPAGE_INDIRECTION, bit2=HAS_CENTROID_RESIDUAL
  gpu_hot_bi_slots   : uint32 (default 65,536; 2x open-addressed uint64 mixed_2 -> row_idx)
  gpu_hot_tri_slots  : uint32 (default 65,536; 2x open-addressed uint64 mixed_3 -> row_idx)
  gpu_hot_uni_slots  : uint32 (default 16,384; embed_tokens fast path)

Pluggable Indirection Entry (optional 64-bit packed word per token_id or hot n-gram bucket):
  [ bits 63..62: tier_codec (0=GPU_HOT, 1=E8_4b, 2=D4_2b, 3=D4STAR_1p5b) ]
  [ bits 61..40: page_id (22 bits -> up to 4.19M 4KB TokenPage blocks!)  ]
  [ bits 39..24: group_centroid_id (16 bits -> up to 65,536 Bayt al-Hikma centroids!) ]
  [ bits 23..00: residual_slot (24 bits -> contiguous page-local NullModem residual offset!) ]
```

**Why these two stacks compose multiplicatively:** Applying `GL(128)^16` sensitivity whitening (`M_h`) **before** `Bayt al-Hikma` centroid clustering & `NullModem` residual quantization makes Euclidean distance in the whitened space **isotropic in downstream `key_proj`/`value_proj` logit sensitivity** — so centroid quantization and `D₄`/`E₈` residual coding both inherit the exact `GL(128)^16` gain at zero runtime cost!

---

## 5. Turnkey Brev `sm_120` `<3-Minute` Live PLE Diagnostic Spec (`diagnose_real_qwen4_ple.py`)

Before committing a single quantization pass during the Brev `g7e.4xlarge` (`RTX PRO 6000 sm_120 95 GiB / 128 GiB RAM`, `$4.80/hr`) build, run this **zero-guesswork `<150 s` (`~$0.20`) streaming diagnostic** directly on real `Qwen/Qwen4-35B-A3B` safetensors shards (`1..10` & `32..33`):

1. **Streaming Zero-OOM Pass over All `128` PLE Shards (`38.15 GiB` on NVMe/RAM, `~45 s`):**
   - Load `layers.1.ple.{key_proj, value_proj, layer_multipliers, ngram_heads_offsets, ngram_heads_vocab_sizes}` from shards `32–33` (`40.1 MiB`) onto GPU `FP64/FP32`, computing exact `16` sensitivity Grams $G_h \in \mathbb{R}^{128 \times 128}$ (`<0.2 s`).
   - Run `100K` tokens of disjoint calibration text (WikiText-2 train + code + multilingual) through `Qwen4ExpTextNGramEmbedding` hash formula (`L1178-1188`) on CPU (`~2 s`) to collect exact empirical bucket frequencies $p_{h,i}$ (for Tier-1/2/3 RAM split) AND exact Top-`64K`/`128K` frequent bigrams & trigrams (for Tier-0 GPU hot cache + real measured hit rate!).
   - Stream each of the `128` shards `[1250028, 128]` BF16 (`320 MB` each, `~0.35 s/shard` on GPU = **`~45 s` total!**) accumulating:
     - Unweighted & Zipf-weighted `128×128` covariance $\Sigma_h^{\text{unw}}, \Sigma_h^{\text{zipf}}$ per head `h=0..15`;
     - Row L2-norm histogram stratified by Zipf frequency decile (verifying hot-vs-cold norm ratio);
     - Cross-head aligned `1024`-dim bigram (`[65536, 1024]`) and trigram (`[65536, 1024]`) hot-cache SVD spectra AND discrete order/head third-difference jerk energy $\|\Delta^3 e_h\|_F^2 / \|e_h\|_F^2$ across sorted head spectra.
2. **Exact Closed-Form Spectral & Condition-Number Diagnostics (`<2 s`):**
   - Compute exact canonical generalized spectrum $\mu_{h,1..128} = \operatorname{eig}(\Sigma_h^{1/2} G_h \Sigma_h^{1/2})$ for all `16` heads, recording:
     - `eta_half_mean` ($\eta_{0.5}$ top-`64` output-weighted energy), `eta_quarter_mean` (top-`32`), `eff_rank_mean` ($r_{\text{eff}}$ out of `128`),
     - Unconstrained optimal gauge condition number $\kappa(M_h^*) = \sigma_{\max}(M_h^*)/\sigma_{\min}(M_h^*)$ and clamped $\kappa_{\text{eff}} \le 16.0$,
     - Measured static + session-LRU hit rates for `16K` unigrams and `64K`/`128K` bigrams + trigrams,
     - Quick `20 s` live `key_proj`/`value_proj` forward-MSE validation on `10,000` held-out tokens comparing `P1` (`MXFP8` vs `4.125b` proj), `P4-RegimeA (r=64)`, `P4-RegimeB (full-rank 1.654 bpw)`, and `P4-Safe2b (2.333 bpw)`.
3. **Deterministic Fail-Closed Auto-Selection Rule (Zero Guesswork!):**
   - **Rule 1 (Mandatory Always-On):** Always fold clamped `GL(128)^16` whitening (`gamma=0.75, kappa_max=16.0`) offline AND protect `key_proj`/`value_proj` at **`MXFP8 8.25 bpw`** (`+10.31 MiB` VRAM).
   - **Rule 2 (Automatic Regime-A vs Regime-B Branch):**
     - If `min_h(eta_half) >= 0.980` **AND** live `10K`-token `ple_rel_mse(P4-RegimeA r=64) <= 0.025`: select **`B2 Pro + PLE-Opt Regime A (r=64)`** (`4.72 GiB` Host RAM, `11.63 GiB` disk, `+282 MiB` free @ `64K`)!
     - Else if live `ple_rel_mse(P4-RegimeB 1%/9%/90%) <= 0.045` (and held-out `ΔNLL <= +0.01` attributable to PLE): select **`B2 Pro + PLE-Opt Regime B (Full-Rank 1.654 bpw)`** (`6.67 GiB` Host RAM, `13.63 GiB` disk, `+239 MiB` free @ `64K`)!
     - Else (ultra-sensitive cold tail): automatically step up to **`B2 Pro + PLE-Opt Safe-2b (10%/90% E8/D4, 2.333 bpw)`** (`8.29 GiB` Host RAM, `15.25 GiB` disk, `+239 MiB` free @ `64K`)!
   - **Total Brev Diagnostic Wall Time:** `~90–150 seconds` (`< 3 min`, `< $0.20` on `g7e.4xlarge`), emitting `ple_diagnostic_verdict.json` directly into the `siliqwen4_quant_packer.py` pipeline.

---

## 6. Verification & Reproducibility Receipts

```bash
# 3x -I bit-exact parity (full 15-seed probe + exact int/Fraction oracle + 10/10 R5 controls)
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 \
  "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/scratch/probe_qwen4_ple_opt.py" --write-json
# Identical stdout SHA-256 across -I -B, -I -O -B, -I -B -W error:
#   6fc3aa9e241339185da0b788d2636e6ee8618e29b6ed6706f1a54ad66e47acbd
# Canonical payload_sha256:
#   209d0a549d72bf00a471e94222813ed85ce7a9bcade373288deac88a28afd235
```

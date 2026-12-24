# SOP-25 x SOP-27 Why-Peel & T1-T4 False-Bedrock Sieve: Strike 1 (Streaming Ridge / Sqrt-RLS on RTX 3080)

**Audited primary artifacts:** `STAGE1_VERDICT.json`, `SUMMARY_STRIKE1_RIDGE_RLS.md`, `PR_PLAN.md`, `operator_audit.json`, `ops.py`, `models.py`, `language.py`, `recall.py`, `bench.py`, `geometry.py`, `gate2_mqar.json`, `gate3_cpython.json`, `gate4_bench.json`, and direct byte-corpus audit of `/usr/lib/python3.14/email/*.py` (`376,707` test bytes).
**Measured 2-PASS / 2-FAIL Split (3 seeds `17, 29, 43`, RTX 3080 Laptop):**
- **Gate 1 PASS (Streaming Regression):** Final MSE `0.000181 / 0.000806 / 0.003156` (`< 0.002x` window-256), `4.728x` faster than full FP32 Cholesky, `0.3103x` CG8 time, shuffled keys MSE `1.013` (`lam=1e-8` failed 2/3 sweeps; `lam>0` breaks anisotropic scaling invariance).
- **Gate 2 PASS (Correlated MQAR, `1.88M` params):** Ridge **`100.000% / 100.000% / 100.000%`** vs DeltaNet **`91.649% / 12.697% / 2.707%`** vs Linear `41.300% / 19.146% / 7.334%` vs Flash `100% / 100% / 99.829%`.
- **Gate 3 FAIL (CPython `2,048` bytes, `1.58M` params):** `Window-512 = 2.3115 BPB`, **`Hybrid (window-ridge-window) = 2.4175 BPB`** (beat `DeltaNet = 2.4717` on all 3 seeds by `+0.0542 BPB`, lost `-0.1060 BPB` to `Window-512`), **`Ridge = 3.1711 BPB`** (`-0.8596` vs Window, `-0.6994` vs DeltaNet).
- **Gate 4 FAIL (`L=4096, B=2, H=3, d=64` fwd+bwd):** `Flash (BF16) = 2.2957 ms`, `DeltaNet (FP32) = 12.9852 ms`, **`Ridge C=64 (FP32) = 14.8980 ms`** (`1.147x` DeltaNet PASS, `6.490x` Flash FAIL).

---

## 1. Surprise A Peel: Why `100.0%` Correlated MQAR Collapsed to `3.171 / 2.418 vs 2.312 BPB` on CPython

### 1.1 T1 Sieve (Prototype & Implementation Audit of `ops.py`, `models.py`, `language.py`)

**One False Suspect Explicitly Ruled Out (Law 1):**
Inspecting `ops.py:31-37` (`innovations`) proves `ridge()` is **100% exact token-by-token causal RLS inside every chunk `C = 64`** (`U = K L^{-T}`, `H = chol(I + U U^T)`, lower-triangular `z.tril() @ r`; verified by `432/432` prefix-mutation checks and `760/760` CPU tests). `models.py:42` also applies `LayerNorm` to `out` before `proj`. Thus neither intra-chunk blindness nor naive output-scale collapse caused the `3.171 BPB` failure.

**Four Verified T1 Root Causes Extracted Directly from Code & Data:**

1. **`gamma = 0.98` Per-Chunk Decay = `2,196`-Token Half-Life -> `96%` Kalman-Gain Suffocation (`models.py:24`, `ops.py:39-47`) [PRIMARY CAUSE OF `3.171 vs 2.472 BPB`]:**
   `models.py:24` calls `ridge(q, k, v, gamma=.98, lam=.01)` where `ops.py:21-25` applies `gamma = 0.98` **once per 64-byte chunk**, NOT once per token! The per-token forgetting factor is `0.98^{1/64} = 0.999684`, giving a **half-life of `2,195.8` tokens** (longer than the entire `2,048`-byte tile!). With unit-norm keys (`||k_t|| = 1`, `models.py:48`), the `64 x 64` Gram matrix accumulates `N_eff(512) = 477.6` (`mean eig = 7.46`) and `N_eff(2048) = 1,523.6` (`mean eig = 23.81`, `N_inf = 3,200`). By the exact RLS innovation gain formula, the weight given to a brand-new local byte collapses as:
   $$\alpha_{\mathrm{new}}(t) = \frac{k_t^\top A_{t-1}^{-1} k_t}{1 + k_t^\top A_{t-1}^{-1} k_t} \approx \frac{d}{d + N_{\mathrm{eff}}(t)} = \mathbf{11.8\%} \text{ at } t=512 \;\longrightarrow\; \mathbf{4.0\%} \text{ at } t=2048.$$
   Compare **`DeltaNet` (`ops.py:80`, `beta = 1.0`, `||k_t|| = 1`)**: its rank-1 orthogonal projection `S_t = S_{t-1} + k_t(v_t - S_{t-1}^T k_t)^T` applies **`100%` exact write gain** to every new local byte and evicts stale writes along isotropic directions at rate `(1 - 1/64)^t` (**half-life = `44.0` tokens**, `50x` faster than `Ridge`'s `2,196` tokens!). That single regime flip explains the paradox directly:
   - In **Gate 2 MQAR (`N = 48 < d = 64`, underdetermined):** `A_t` has a 16D nullspace (`lam = 1e-4`), so `Ridge` gets `~100%` gain AND exact zero-interference whitening (`100.0%`), whereas `DeltaNet`'s rank-1 projection overwrites shared `rho = 0.80/0.95` directions (`12.7% / 2.7%`).
   - In **Gate 3 CPython (`N = 2,048 = 32 d`, massively overdetermined):** `Ridge` freezes into a stale `2,000`-byte global average (`4.0%` local write gain), unable to track local `1..16`-byte Python syntax (`"self."`, `"    "`, `"def "`), while `DeltaNet` tracks a fresh `~44`-byte local window (`2.472 BPB`, beating `Ridge` by `+0.70 BPB`)!

2. **RoPE (`models.py:48`) Scrambles Long-Range Content Keys Inside `Ridge`:**
   `Block.forward` rotates `(q, k)` by absolute RoPE phases (`theta_j = 10000^{-j/32}`) BEFORE `ridge(q, k, v)`. Unlike softmax attention (which depends only on relative `q_0^T R_{s-t} k_0` and isolates offsets via exponential sharpness), `Ridge` accumulates absolute rotated outer products `R_s k_0 k_0^T R_s^T` in `A_t`. Exact phase audit across the 32 RoPE pairs:
   - `dt = 64`: `13/32` (`40.6%`) rotated `>= 90 deg` (`mean cos = +0.4346`);
   - `dt = 512`: `21/32` (`65.6%`) rotated `>= 90 deg` (`mean cos = +0.1854`);
   - `dt = 1,536`: `24/32` (`75.0%`) rotated `>= 90 deg` (`mean cos = -0.0500`).
   Consequences: (i) repeated tokens fill all 64 dimensions of `A_t` within the first chunk (accelerating Kalman-gain saturation); (ii) querying a repeated identifier across `dt = 512..2048` fails because `66%-75%` of key coordinates are phase-scrambled!

3. **3-Layer Depth Tax in `Hybrid = ['window', 'ridge', 'window']` (`models.py:56`):**
   Replacing Layer 2 of a 3-layer byte LM removes `33%` of local softmax depth, specifically breaking the 2-layer contiguous softmax composition used for byte-level induction heads. Direct proof from `gate3_cpython.json` (mean across 3 seeds):
   - `first512`: `Hybrid 2.4643` vs `Window 2.3627` (**`+0.1016 BPB` penalty right inside the first 512 bytes!**);
   - `after512`: `Hybrid 2.4011` vs `Window 2.2936` (`+0.1075 BPB`);
   - `after1024`: `Hybrid 2.3873` vs `Window 2.2792` (`+0.1081 BPB`).
   The deficit is completely flat from byte `0` to byte `2,048`: `Hybrid` paid a `-0.102 BPB` local depth tax and extracted **`-0.006 BPB` (zero)** net horizon benefit beyond position 512 (because RoPE scrambled long-range keys in Layer 2!). Yet even handicapped, **`Hybrid` beat `DeltaNet` on ALL 3 seeds (`+0.0542 BPB`) in `1.48x` less wall time (`19.8s vs 29.4s`)!**

4. **Gate 3 Tile-Reset Horizon Confound (`language.py:12`, Direct Corpus Measurement):**
   Direct audit of all `20` CPython test files (`/usr/lib/python3.14/email/*.py`, `376,707` bytes, `25,998` identifiers at `pos >= 512` inside `2,048`-byte tiles):
   - **`46.85%` (`12,180`)** already repeat within `< 512` bytes (**`Window-512` sees them directly!**);
   - **ONLY `10.55%` (`2,744`)** repeat exclusively in `[512, 2048)` inside the same tile (the sole window where `Ridge` holds an information advantage);
   - **`20.31%` (`5,280`)** appeared in an **earlier `2,048`-byte tile of the same file**, erased by tile-reset in `language.py:12`!
   Thus demanding `>= +0.20 BPB` over `Window-512` on reset `2,048`-byte tiles was structurally capped by the tile horizon itself.

---

### 1.2 T2 Sieve: Fundamental Mathematical Separation (What Survives Even After Fixing T1)

Even after repairing `gamma`, removing RoPE from `Ridge`, and adding `Ridge` in parallel rather than replacing Layer 2, a **real, irreducible `T2` mathematical obstruction** separates L2 linear associative regression from softmax attention:

$$\text{Linear Ridge (`rank <= d=64`):} \quad W_t^* = \arg\min_{W \in \mathbb{R}^{d \times d_v}} \sum_{s \le t} \gamma^{t-s} \|W^\top k_s - v_s\|_2^2 + \lambda \|W\|_F^2 = A_t^{-1} B_t, \qquad y_t^{\mathrm{ridge}} = (W_t^*)^\top q_t.$$
$$\text{Softmax Attention (`rank = N`):} \quad a_t^* = \arg\max_{a \in \Delta_t}\!\Big(\tau^{-1} \sum_{s \le t} a_s \langle q_t, k_s \rangle + H(a)\Big), \qquad y_t^{\mathrm{attn}} = \sum_{s \le t} a_{t,s}^* v_s.$$

- **Underdetermined / Sparse-Write Correlated Regime (`N_eff <= d`):** `Ridge` is **Bayes/Gauss-Markov optimal**, achieving exact zero-interference recovery (`W^* k_s = v_s`) even at `0.95` key cosine similarity (where 1st-order `DeltaNet` collapses to `2.7%`), and can even output signed combinations outside `conv(V)` (`operator_audit.json`).
- **Overdetermined Discrete-Syntax Regime (`N_eff >> d`):** In raw-byte LM, hundreds of distinct local `n`-gram patterns collide in `R^{64}`. Softmax attention (`models.py:16`, `q*8, k*8` => `tau^{-1} = 8.0`, `e^8 = 2,981x` peak-to-orthogonal selectivity) packs `exp(Omega(d))` quasi-orthogonal keys via Johnson-Lindenstrauss and performs sparse winner-take-all selection. Linear `Ridge` is forced to return the **rank-`<= 64` L2 conditional mean** across colliding keys, suffering an irreducible bias-variance floor `Omega((N_eff - d)/N_eff)` whenever active syntactic state rank exceeds `d`.
- **Conclusion on Surprise A:** Pure `Ridge` (`3.171 BPB`) failed from a **~70% T1 (`gamma=0.98/chunk` + RoPE) + ~30% T2 (linear rank-64 L2-mean ceiling)** compound. Pure `Ridge` CANNOT replace local softmax for raw-byte syntax (`T2`), whereas **T1-repaired NoPE `Ridge` in a parallel long-range memory role** HAS NOT YET BEEN TESTED fairly!

---

## 2. Surprise B Peel (T3 Hardware Wall): Why `Ridge C=64` Took `14.898 ms` (`6.49x` Flash) at `L = 4096`

### 2.1 Exact Breakdown of the `14.898 ms` vs `2.296 ms` Gap (`ops.py:31-48` & `gate4_bench.json`)
At `L = 4096, B = 2, H = 3, C = 64, d = 64` (`384` batched `64 x 64` solves), ONE `ridge()` forward+backward executes **SEVEN separate un-fused `FP32` cuSOLVER / `trsm` calls** (`gate4_bench.json` microbench):
1. `factor(a)` (`1x cholesky`: **`1.185 ms`**) + `cholesky_solve(b, l)` (**`1.395 ms`**) = `2.580 ms` (cross-chunk prior);
2. Inside `innovations()`: `whiten_right(k, l)` (`0.830 ms`) + `factor(I + u u^T)` (`1.185 ms`) + `solve_triangular(h, v-kw)` (`0.830 ms`) + `whiten_right(q, l)` (`0.830 ms`) + `whiten_right(..., h)` (`0.830 ms`) = **`4.505 ms`** (**`63.6%` of all solve time spent purely on intra-chunk `innovations`!**).
3. Total 7 cuSOLVER/trsm calls = **`7.085 ms`**, plus `6` prefix-doubling `torch.cat` allocations (`ops.py:22`), `FP32` GEMMs (`0.345 ms` each), and ~`40` PyTorch eager kernel launches = **`14.898 ms`**.
4. Meanwhile `Flash (BF16)` executes **ONE fused Ampere Tensor Core kernel in `BF16`** (`2.296 ms`, `4x` peak Tensor Core throughput + `2x` memory bandwidth over `FP32`). Note that even `DeltaNet (FP32)` with ZERO Cholesky calls took `12.985 ms` (`5.66x` Flash) in un-fused PyTorch `FP32` (`Ridge` is only `1.147x` DeltaNet!).

### 2.2 Measured Scaling Law & Crossover `L^*` (From `STAGE1_VERDICT.json`)
- Measured growth `L = 2048 -> 4096`: `Flash` grows **`2.766x`** (`0.8299 -> 2.2957 ms`, fit `0.2560 u + 0.0795 u^2 ms`, `u = L/1024`); `Ridge C=64` grows **`2.106x`** (`7.0752 -> 14.8980 ms`, linear `3.7245 u ms`).
- **Crossover lengths `L^*`:**
  - Current un-fused PyTorch `FP32` `Ridge` (`7` solves/layer): **`L^* ~ 44,700` tokens**.
  - **Immediate PyTorch algorithmic cut (NO custom CUDA needed!):** Inside a parallel Hybrid where `Window-512` handles all local intra-chunk tokens, **delete `innovations()` completely** (chunk-boundary-only `y_c = Q_c W_{c-1}`!) and raise `C: 64 -> 128` (`192` solves instead of `384`): drops `7` cuSOLVER calls (`7.085 ms`) -> **`2` calls (`1.29 ms`, `5.5x` solve cut!)**, shrinking layer wall time from `~14.9 ms` to **`~3.5-4.5 ms` (`~1.5x-2.0x` Flash at `L = 4096`, crossover `L^* ~ 12K-15K`)**!
  - **Fused Triton/CUDA kernel (`BF16` GEMMs + `16 KiB` SRAM `FP32` Cholesky):** `5x` total speedup gives **`1.30x` Flash right at `L = 4096`** and **`L^* ~ 6,300` tokens**.

---

## 3. T4 Actionable Decision: Preregistered 15-Min Stage-1b Test + Immediate `weft` PR #1 Framing

### 3.1 Verdict
**Do NOT replace local softmax attention with pure `Ridge` (`T2` L2-mean rank-`d` wall is real).** Instead:
1. **Ship `Moissanite-Labs/weft` PR #1 NOW** using `PR_PLAN.md` as an honest, bit-verified **`N0/N1` positive+negative benchmark PR** (`tools/streaming-ridge-recall/`): report the verified **`100.0% vs 12.7%/2.7%` correlated MQAR win** (`73,728/73,728` exact hits, Gate 1 `4.73x` Cholesky speedup, `432/432` prefix & `6/6` fault checks) alongside the **honest negative boundaries** (`3.171/2.418 vs 2.312 BPB` CPython with `gamma=0.98/chunk`+RoPE, `6.49x` un-fused FP32 latency vs BF16 Flash at `L=4096`, `lam=1e-8` Cholesky failure, `lam>0` anisotropic scale shift).
2. **Run a crisp 15-minute preregistered Stage-1b test on the idle RTX 3080** to resolve cleanly whether T1-repaired `Ridge` wins in its **true niche** (parallel long-range correlated memory beyond `Window-512`) or should be retired from raw-byte LM in favor of discrete `PY-Gauge` caches!

### 3.2 Exact 15-Minute Stage-1b RTX 3080 Specification (Seeds `17, 29, 43`, Matched `1.58M` Params)
- **Repairs Applied (Fixing ALL 4 T1 Flaws Simultaneously):**
  1. **Multi-scale per-head decay** `gamma_h = (0.25, 0.70, 0.96)` per chunk (half-lives `32 / 124 / 1,087` tokens; cures `4%` Kalman-gain death on Head 0 while preserving long horizon on Head 2).
  2. **NoPE on `Ridge` `(q, k)`** (remove RoPE before `ridge()`, restoring `1.0` cosine similarity on repeated identifiers across `dt = 512..8192`; keep RoPE on `Window-512`!).
  3. **Parallel Chunk-Boundary Hybrid (`out = window_512(x) + gate * ridge_boundary(x)`, `C = 128`, zero-init per-head scalar `gate`)** across all 3 layers (zero depth loss vs `Window-512`, FFN width trimmed from `896` to exact `1.58M` param parity; deletes `innovations()` -> cuts 7 cuSOLVER calls to 2!).
  4. **True Long-Horizon Evaluation:** (a) Document-continuous `L = 4,096` CPython tiles (retaining the `20.31%` cross-tile identifier repeats erased at `L = 2,048`!); (b) Pure-`Ridge` T1 ablation on `L = 2,048` (`gamma_h` + NoPE vs Strike 1's `3.171 BPB`); (c) **Cross-Window Correlated Identifier Recall** (`48` correlated definitions at `0..511`, `1,536` bytes distractor code, queries at `2,048..4,096` where `Window-512` is blind!).
- **Ruthless Stage-1b Kill Gates (All 3 Seeds Required):**
  - **G1b-1 (T1 Root-Cause Confirmation):** Multi-scale `gamma_h` + NoPE improves pure `Ridge` on `L = 2,048` CPython by **`>= +0.40 BPB`** (`3.171 -> <= 2.77`).
  - **G1b-2 (Long-Context Code LM):** Param-matched `Window-512 + Parallel Chunk-Boundary NoPE Ridge` beats `Window-512` on `L = 4,096` CPython overall AND by **`>= +0.05 BPB` beyond position `512`**. (KILL Ridge for raw-byte code LM if `<= 0.00 BPB` -> route long-range code memory to Act 6 `PY-Gauge`!)
  - **G1b-3 (Cross-Window Correlated Recall):** Parallel Hybrid hits **`>= 90%`** at `pos > 2,048` where `Window-512 < 5%` and `DeltaNet < 25%`.
  - **G1b-4 (Latency Gate):** Chunk-boundary `C = 128` Ridge cuts overhead from `6.49x` to **`<= 2.5x` Flash** at `L = 4,096` (and **`<= 1.35x` Flash** at `L = 8,192`).

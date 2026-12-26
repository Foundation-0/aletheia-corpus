# Portal 810 Excavation Report — `mbzuai-oryx/LoopedWSP` (`LPI-363`)

**Date:** 2026-12-26 · **Portal ID:** `810` · **Ledger ID:** `LPI-363` · **Constraints:** Strict H4 (**zero Claude executed**, **zero local CUDA**, **zero `chabi/` touched**, **zero external GitHub issues/PRs opened**). Read-only static + CPU-only (`CUDA_VISIBLE_DEVICES=""`) verification.

---

## 1. Repository Inventory (`SOP-9`, `K-11` Full-Implementation Audit)

- **Repo:** `https://github.com/mbzuai-oryx/LoopedWSP` (`private=false`, `size=29,042 KiB`, `166★`, `29` forks, `Python`, **MIT License**, `CONTRIBUTING.md`: **absent**, `CODE_OF_CONDUCT`: absent).
- **Branches (`2`):** `main@faa5fa4f7fc5c0d82a7a47895ad7521d9cbc40dd` (default), `gh-pages@af3b3b0056dbb015bba8d4b576169fa179da4e0e` (blog post + interactive JS demos). **Tags:** `0`.
- **Commit Log (`8` commits on `main`, `2026-11-23` → `2026-12-25`):**
  - `986e2a7e` (2026-11-23, `ahmedheakl`): initial release (code, weights, prompts).
  - `2752cd9f` (2026-11-23, `ahmedheakl`): link HF Space.
  - `70b875ae` (2026-12-01, `python-arch`): `weights/run_grid.py` (5×5 window + fixed-point stop) + `chess_v13..v16`.
  - `eaf9d702` (2026-12-01, `python-arch`): chess README clarification.
  - `ced6af4f` (2026-12-25, `ahmedheakl`): add arXiv `2612.41432` badge + citation.
  - `8b97f86f` (2026-12-25, `bingdongni`): PR #3 parallel causal prefill + bounded `2^20`-score attention tiles (`MAX_SCORES = 2**20`).
  - `cdb1f939` (2026-12-25, `ahmedheakl`): link HF model repo `ahmedheakl/LoopedWSP`.
  - `faa5fa4f` (2026-12-25, `python-arch`): merge PR #3.
- **PRs (`2`) & Issues (`1`):**
  - **PR #1 [OPEN]** (`YannisDC`, `2026-11-26`, `training-study/copy-plateau@e6ec2fdd`, `+5,337/-0`, `179` files): adds `training_study/` diagnosing SGD's 0% maze result (copy-plateau trap, near-zero neighbor attention gradient, unsupervised-channel drift `~1,000×` over 10 loops). Fix: in-loop rounding (`--no_st`, no grad across loops), 8-loop self-rollout training, 5×5 local window + relative-position bias, summed margin penalty → 100% up to 61×61 (3/3 seeds, per-loop supervised imitation of written block, not discovery). **Do not duplicate this study.**
  - **Issue #2 [CLOSED]** (`NielsRogge`): HF release request; closed 2026-12-25 after uploading `https://huggingface.co/ahmedheakl/LoopedWSP`.
  - **PR #3 [CLOSED/MERGED]** (`bingdongni`, `2026-12-25`, `bounded-causal-prefill`, `+77/-11`, `3` files): causal prompt prefill + query-chunked `attend()` (`MAX_SCORES=2**20`, skip caches when `max_new == 1`) + `weights/test_run.py` (3 unit tests).
- **Primary Paper Authors (`arXiv:2612.41432`, `cs.LG/cs.AI/cs.CL`):** Abdelrahman Elsayed (`python-arch`), Ahmed Heakl (`ahmedheakl`), Abdelrahman Shaker (`amshaker`), Fahad Khan, Salman Khan (MBZUAI Oryx). Note: blog/CITATION `authors` also lists an LLM string, omitted from the arXiv record.
- **Repo Tree:** `143` files (`weights/networks/` 10 models, `weights/more_networks/` 19 models incl. `chess_v13..16`, `maze_size_{1k,5k,10k,20k,40k}`, `sudoku_{extreme,loop_limit}`, `graphwalks`, `satlib`, `clrs_{lcs_length,mst_prim,scc}`, `planbench_{blocksworld,mystery_blocksworld,logistics}`, plus `weights/run.py` (386L), `weights/run_grid.py` (89L), `weights/test_run.py` (43L), `weights/more_networks/runner/{looped.py (229L), flops.py (31L)}`, and `prompts/`).

---

## 2. Exact Architecture, Loop Rules & Decoded Equations (`K-11`)

### Generic Norm-Free Looped Residual Block (`weights/run.py:5-14`, `runner/looped.py:6-13`)
- Embedding: $h^{(0)}_i = \sum_{f=1}^F E_f[T_{i,f}]$ (no RMSNorm/LayerNorm anywhere).
- Shared block repeated $R(n) = c + a \lceil n / b \rceil + g \lceil \log_2 \max(n, 2) \rceil$ times (`run.py:152-155`, `looped.py:86-87`):
  - $h \leftarrow h + \operatorname{concat}_m\!\left(\operatorname{softmax}(Q_m h (K_m h)^\top / \sqrt{d_{k,m}} + M_m) V_m h\right) W_{o,m}$
  - $h \leftarrow h + \operatorname{ReLU}(h W_1 + b_1) W_2 + b_2$
- Readout: $\ell = h W_{\text{out}} + b_{\text{out}}$ (last token or every token; greedy argmax or `emit` alphabet).
- **All `29` released networks store `float64` weights with zero quantization.**

### Complete Network Summary (Measured Directly from `.json` + `.npz`)

**A. `weights/networks/` (10 networks, `run.py`, all sparse COO `.shape/.idx/.val`)**

| Network | $L$ | Heads/layer | Mask | RO | Loop rule (`n`, c, a, b, g) | `tot` | `nnz` | $|w|$ range |
|---|---:|---|---|---|---|---:|---:|---|
| `maze` | 1 | `[4]` | `none` | `all` | `input, 0, 2, 1, 0` | 19,936 | 922 | `[5.0e-1, 1.6e+4]` |
| `parity` | 1 | `[1]` | `causal` | `last` | `input, -1, 1, 1, 0` | 24,766 | 8,227 | `[5.0e-1, 1.7e+7]` |
| `chains` | 1 | `[1]` | `none` | `last` | `input, 0, 1, 1, 0` | 4,763 | 698 | `[5.0e-1, 1.0e+4]` |
| `graph` | 3 | `[2,1,2]` | `none` | `last` | `input, 0, 1, 1, 0` | 6,966 | 644 | `[5.0e-1, 8.7e+5]` |
| `hanoi` | 1 | `[1]` | `causal` | `last` | `input, 2, 0, 1, 0` | 427,654 | 3,686 | `[1.0, 8.4e+6]` (**int**, 25 uniq) |
| `checker` | 1 | `[1]` | `causal` | `last` | `input, 3, 0, 1, 0` | 10,008,568 | 11,062 | `[1.0, 1.6e+4]` (**int**, 7 uniq) |
| `dyck_languages` | 2 | `[1,1]` | `none` | `last` | `call, 12, 0, 1, 0` | 58,695 | 8,492 | `[1.0, 2.0e+8]` |
| `boolean_expressions` | 2 | `[4,2]` | `none` | `last` | `call, 0, 1, 1, 0` | 183,856 | 6,756 | `[1.0, 4.2e+6]` |
| `shuffled_objects` | 9 | `[4,1,3,2,1,0,1,0,1]` | `prefix` | `last` | `input, 2, 0, 1, 1` | 6,663,936 | 40,317 | `[1.0, 8.6e+8]` |
| `web_of_lies` | 27 | `[8,1,3,1,1,1,0..0,3,1,0]` | `prefix` | `last` | `input, 14, 1, 20, 0` | 10,903,996 | 44,550 | `[1.0, 1.5e+9]` |

**B. `weights/more_networks/` (19 networks, `runner/looped.py`, highlights)**

| Network | $d$ | $F$ | $L$ | Loop rule (c, a, b, g) | `tot` | `nnz` (`%`) | $|w|$ range |
|---|---:|---:|---:|---|---:|---:|---|
| `maze_size_1k` | 12 | 2 | 1 | `1415, 0, 1, 0` | 928 | 136 (14.66%) | `[2.4e-3, 3.1e+7]` |
| `maze_size_5k` | 28 | 11 | 2 | `0, 1, 2, 0` | 4,359 | 259 (5.94%) | `[1.2e-16, 1.0e+5]` |
| `maze_size_10k` | 20 | 10 | 1 | `480, 0, 1, 0` | 4,380 | 392 (8.95%) | `[5.0e-1, 4.0e+3]` |
| `maze_size_20k` | 25 | 3 | 1 | `0, 1, 2, 0` | 7,682 | 326 (4.24%) | `[5.0e-1, 1.0e+6]` |
| `maze_size_40k` | 40 | 5 | 2 | `500, 0, 1, 0` | 8,876 | 428 (4.82%) | `[5.0e-1, 8.0e+5]` |
| `sudoku_extreme` | 372 | 2 | 5 | `40000, 0, 1, 0` | 2,973,688 | 17,014 (0.57%) | `[2.5e-1, 2.0e+4]` |
| `sudoku_loop_limit` | 456 | 2 | **60** (12×5 identical!) | `1000, 0, 1, 0` | 33,427,487 | 267,855 (0.80%) | `[2.5e-1, 1.0e+3]` |
| `graphwalks` | 352 | 87 | 2 | `400, 0, 1, 0` | 8,334,331 | 7,777 (0.09%) | `[6.1e-17, 8.1e+5]` |
| `satlib` | 188 | 5 | 5 | `0, 1, 1, 0` | 1,649,641 | 27,228 (1.65%) | `[6.2e-19, 1.0e+7]` |
| `clrs_lcs_length` | 227 | 2 | 4 | `12, 0, 1, 0` | 833,752 | 334,313 (40.10%) | `[2.4e-4, 1.0e+7]` |
| `clrs_mst_prim` | 43 | 4 | 5 | `2, 1, 24, 0` | 477,077 | 13,515 (2.83%) | `[3.2e-6, 2.0e+10]` |
| `clrs_scc` | 641 | 2 | 7 | `12, 1, 16, 0` | 9,785,608 | 40,061 (0.41%) | `[5.0e-1, 6.4e+4]` |
| `planbench_blocksworld` | 487 | 2 | 1 | `16, 0, 1, 0` | 9,470,595 | 482,146 (5.09%) | `[6.2e-19, 6.9e+4]` |
| `planbench_mystery_bw` | 450 | 2 | 1 | `16, 0, 1, 0` | 8,653,382 | 481,867 (5.57%) | `[6.2e-19, 6.9e+4]` |
| `planbench_logistics` | 1327 | 2 | 1 | `20, 0, 1, 0` | 33,613,387 | 494,054 (1.47%) | `[6.2e-19, 6.9e+4]` |
| `chess_v13..v16` | 8746–8774 | 2 | 31 (93 heads) | `100000, 0, 1, 0` | 461M–471M | 158.6K–160.9K (**0.03%**) | `[1.6e-2, 4.2e+6]` |

### Key Decoded Operators (Directly from `.npz` Weights)
1. **`maze.npz` (`d=35, L=1, 4 heads of (dk=8, dv=8), d_ff=86`, `b2=0, out.b=0`):**
   - **Parabolic Lifting Attention:** `emb.row[r]` writes $(r, r^2)$ to dims `[1,3]`, `emb.col[c]` writes $(c, c^2)$ to `[2,3]` so $h_3 = r^2 + c^2$. For cardinal offset $(\Delta r_h, \Delta c_h) \in \{(+1,0),(0,-1),(0,+1),(-1,0)\}$ (`D,L,R,U`), `Wq` writes $200\sqrt{8}\,(r_i+\Delta r_h,\, c_i+\Delta c_h,\, -\tfrac12) = (\pm 565.6854, \dots, -282.8427)$ against `Wk` selecting $(r_j, c_j, r_j^2+c_j^2)$. Hence $q_i \cdot k_j / \sqrt{8} = -100\|p_j - (p_i+\Delta_h)\|_2^2 + \mathrm{const}(i)$ ($\beta=100$; outside 5×5 stencil $\le e^{-400} \approx 1.9\times 10^{-174}$).
   - **$\mathbb{Z}/3\mathbb{Z}$ Cyclic Distance Register + Hard-Step $\tau(z)=\operatorname{ReLU}(z)-\operatorname{ReLU}(z-1)$:** bipartite grid parity guarantees $d(n)-d(c)=\pm 1$, distinguishable mod 3 (since $+1 \not\equiv -1 \pmod 3$). Half-integer `b1` thresholds (`-0.5, -1.5, -2.5, -3.5`) give margin `0.5` on binary flags, and 40 cleanup ReLUs compute $s - \operatorname{ReLU}(s) + \operatorname{ReLU}(-s) = 0$.
   - **Monotone Absorbing Fixed Point:** Wave visits $S$ at loop $D=d(S)$, path traces back along `D<L<R<U` tie-break pointers to $G$ at loop $2D$. `run_grid.py:60` stops at `np.array_equal(h2, h)` (verified `11.4×–28.6×` early stop on 5 random 30×30 mazes: 63–158 loops vs 1,800).
   - **Active-frontier skip** claimed for 100K×100K maze (blog text line 312) is **NOT shipped** in `run_grid.py`.
2. **`hanoi.npz` & `checker.npz`:** **Exact integer weights** (`hanoi`: 25 unique vals, max `8,388,608 = 2^23`; `checker`: 7 unique vals, max `16,384 = 2^14`), **`Wq = Wk = 0`** (pure uniform causal prefix averaging $\frac1t \sum_{j \le t} v_j$ decoded by integer ReLU thresholds).
3. **`maze_size_1k` (928 params, 136 nnz):** `emb.0` uses `ord(ch) % 7` hashing (`#→0, G→1, \n→3, ' '→4, S→6`) — non-maze chars colliding mod 7 silently alias to walls/goals/start.
4. **`sudoku_loop_limit` (60 layers, 33.4M params):** Literally duplicates the same 5-layer block **12×** (`L0.W1 == L5.W1: True`) to satisfy `R <= 1000` (12× storage bloat vs shared sub-block).
5. **IEEE-754 Trig Residue Stored as Sparse Nonzeros:** `graphwalks` `emb.4..11` stores `6.123233995736766e-17` ($\cos(\pi/2)$); `maze_size_5k` `emb.9` stores `1.2246467991473532e-16` ($\sin(\pi)$); `planbench_blocksworld` `emb.1.val` stores **`37,278`** entries $< 10^{-12}$ (min `6.19e-19`) and **`49,908 / 482,146` (`10.35%`)** entries below $\varepsilon_{\text{f32}} \cdot \max|w|$.

---

## 3. Verified Live Bugs, Precision Walls & Sparsity Checks (`CPU-only`)

| Check | Result | Anchor |
|---|---|---|
| `weights/test_run.py` | **3/3 PASS** (`0.114s`) | `weights/test_run.py` |
| `satlib` empty input `""` | **CRASH:** `ValueError: zero-size array to reduction operation minimum` (`satlib/tokenizer.py:55` explicitly returns `_empty()` `(0,5)`, then `looped.py:98` calls `T[:,f].min()`) | `runner/looped.py:98` |
| `looped.py --backend torch32` on CPU | **CRASH:** `RuntimeError: No viable backend for scaled_dot_product_attention` (even though `looped.py:148` falls back to `dev="cpu"`, line 165 pins `SDPBackend.EFFICIENT_ATTENTION`) | `runner/looped.py:148,165` |
| `run_grid.py` with `n=129` | **CRASH:** `IndexError: index 128 is out of bounds for axis 0 with size 128` (missing side-length guard vs `run.py`'s `ValueError`) | `weights/run_grid.py:39` |
| `chess_v16` RAM + FLOPs | **1,950× RAM waste & CAP refusal:** `dense_fp64 = 3.765 GB` vs `sparse_raw = 1.93 MB` (`176` sparse, `0` dense arrays; `L22.W1` alone is `938 MB` dense, `0.045%` nnz). `FL.count(n=80, R=100k) = 7.507e15 > CAP=5e15` vs `sparse_FL = 3.151e12` (**2,382.1×** reduction; `115,722` linear nnz). | `runner/looped.py:55`, `runner/flops.py:21` |
| Naive `run.Sparse` (`np.add.reduceat`) | **HONEST NEGATIVE:** `0.5×` slower than dense BLAS on `sudoku_extreme` `L4.W1 (372, 2878, nnz=7520)` (`1051 ms` vs `550 ms` for 50 calls, `max_err=1.78e-15`) because `x[:, rows] * vals` materializes `(n, nnz)` temporaries. Compiled CSR/C kernel required! | `weights/run.py:50` |
| Parabolic lifting FP32 collapse (`maze.npz`) | **Exact failure at `side=2048`:** `31×31` FP32 passes (`valid=True, shortest=True, smallest=True, loops=88`). Corner `q·k_max` grows as `400·side²`; at `side=1024`, `Δs=[0,-80,-112,-80]` (20% ULP error); at **`side=2048`**, `Δs=[0,0,0,0]`, **`target_w=0.2500`** (4-way tie collapse!). Analytic onset: $\operatorname{ulp}(400 s^2) \approx 100 \Rightarrow s \approx 1448$. | `weights/networks/maze.npz` |
| `clrs_lcs_length` `numpy` vs `numpy32` | Exact match (`len=56`, `n=130, R=12, dense_FL=9.85e8`). | `more_networks/clrs_lcs_length` |

*(Unverified minor note: `run.py:199` `answer()` indexes `gen[0]` without empty-`gen` check for `parity/chains/graph`; `sudoku_extreme/tokenizer.py` returns `[]` → `(0,)` failing `T.ndim==2` on `""`; `planbench_blocksworld` tiny-entry pruning effect not yet ablated.)*

---

## 4. Author-Graph Summary (Full DAG in [`LINK_DAG.md`](LINK_DAG.md))

Top 5 public adjacent repos (`mbzuai-oryx`, `ahmedheakl`, `python-arch`, `amshaker`; HF scanned):
1. `ahmedheakl/CASS` (MIT, `38★`, ACL 2026) — CUDA→AMD transpilation; intersects `kernels` & `holoemit` compiler parity.
2. `ahmedheakl/Guaranteed-Guess` (MIT, `8★`, EMNLP 2025) — test-verified CISC→RISC transpilation; intersects `FTLC`/parity & `math0`.
3. `mbzuai-oryx/S2-JEPA` (Apache-2.0, `11★`, ICLR 2027) — self-sparsifying JEPA representations; intersects `quant`/sparsity.
4. `amshaker/GroupMamba` (MIT, `145★`, CVPR 2025) — group visual SSM; intersects `weft` & `kernels#41` packed S5 scan.
5. `ahmedheakl/VQS` (`9★`, **no license**) & `mbzuai-oryx/Grounded-Self-Evolving-Curriculum` (`10★`, `NOASSERTION`, ICLR 2027) — program-verified self-evolution & grounded trust.

---

## 5. Turn-0 Domain-Stripped Interposition (`SOP-19`, `SOP-16`)

`portal_ingest_interpose.py` on stripped bare operators (`interpose_result.json`, `rag_available=true`): **2/7 keyword pillars hit** — `architecture_silicon` (`score=3`, `recurrent_loop_state_transport`: `track-s164`, `track-s156b`, `track-s126`, `track-s189`) and `optimization_quantization` (`score=2`, `discrete_sign_pruning_mask`: `track-s77`, `track-s31`, `track-s67`, `track-s175d`). RAG #1–#8 hit `track-s47` (Hamming Construction-A), `track-s30`, `track-s19a`, `track-s20b`, `track-s15d`, `repo:Foundation-0/ramanujan`, `track-s49b`.

### Exact Structural Seams & Law-5 Obstructions
- **`Moissanite-Labs/weft#557`** (*BoundedLLG fixed-point + Q1.15/W8A8*) — **exact seam:** `LoopedWSP` uses discrete $\tau(z)$ half-integer snapping to reach an absorbing fixed point $h^*=f(h^*)$ without norm layers; PR #1 proved unsupervised continuous channels drift `~1,000×`/10 loops without in-loop rounding. **Obstruction (Law 5):** `BoundedLLG` is norm-preserving/dissipative continuous geometry, whereas `maze.npz` is a non-expansive Boolean monotone lattice map (different contraction proof).
- **`Moissanite-Labs/weft#560`** (*causal Poincaré $\mathbb{H}^3$ ball rounding + depth-distributed `M3`*) — **exact seam:** `maze.npz` parabolic lifting $(r,c,r^2+c^2)$ fails in FP32 at `side=2048` due to $O(s^2)$ cancellation; bounded-ball / relative-coordinate kernels eliminate the quadratic dynamic-range wall!
- **`Moissanite-Labs/kernels#46` (`NVFP4/MXFP8 CPU`) / `#45` (`SL(2,C) Spinor-WY`) / `#41` (`packed S5 prefix scan`)** — **exact seam:** `hanoi`/`checker` (`Wq=Wk=0` uniform causal prefix mean, exact integers!) and `parity`/`chains` (`R = n` sequential 1-hop state propagation) map directly to **associative prefix scans (`O(log n)` parallel depth instead of `R = n` serial loops!)**; `chess_v16` (`0.03%` nnz) needs a **compiled CSR/packed sparse CPU kernel** (`np.add.reduceat` failed at `0.5×`).
- **`Moissanite-Labs/quant#218` (`dory2_stage2b` rollback/WY/A3 rounding) & `ML-5` (`KH+QC-5+V` gauge)** — **exact seam:** `LoopedWSP` demonstrates *exact post-rounding invariant preservation* (`SOP-25 / kaizen-delta-26`) at the extreme: `0.5`-margin $\tau(z)$ resists `e^{-100}` softmax leak, yet `0.1%` position-table noise breaks ~40% of mazes (PR #1), and `planbench_blocksworld` has `10.35%` weights below $\varepsilon_{\text{f32}}\max|w|$.
- **`Foundation-0/math0` (`LPI-358..362`)** — **exact seam:** `LoopedWSP` fixed points + $\mathbb{Z}/3\mathbb{Z}$ parity separation + `maze` FP32 collapse bound ($s \ge 1448 \Rightarrow \text{ulp}(400s^2) \ge 100$) are clean pure-`Init` Lean 4 proof targets (zero-float exact $\mathbb{Q}/\mathbb{Z}$ verification of the `tau` transition table and $\mathbb{Z}/3\mathbb{Z}$ theorem, plus induction to $2D$).
- **`Foundation-0/bayt-al-hikma` (`SOP-16`):** **0 keyword hit (Law 5 explicit null)** — no classical manuscript primitive claimed without exact algebraic isomorphism (possible distant analogy: iterated fixed-point / modular-3 arithmetic, not interposable without smuggling).

---

## 6. Ranked `SOP-23` Contribution Candidates (NOT Opened Yet — Staged for PI Approval)

License: **MIT** (`LoopedWSP`), no `CONTRIBUTING.md`. Zero duplication of open PR #1 or merged PR #3.

1. **`P1` — `READY_TO_STAGE` | Fix 3 reproducible runner crashes + add regression tests (`runner/looped.py:98,165`, `weights/run_grid.py:39`)**:
   - Empty-input guard in `looped.py:98` (`if T.shape[0]:` — fixes `satlib` `ValueError` matching `satlib/tokenizer.py:55` `_empty()`).
   - CPU fallback for `torch32` in `looped.py:165` (avoid `SDPBackend.EFFICIENT_ATTENTION` on `dev=="cpu"` or raise clear message; fixes `RuntimeError`).
   - Grid side guard in `run_grid.py:39` (`if n > len(W["emb.row"]): raise ValueError(...)`; fixes silent `IndexError` at `n=129`).
   - Tiny (~15 LOC + 3 unit tests), instant mergeability.
2. **`P2` — `READY_TO_STAGE` | Sparse CSR/C linear runner + sparse-aware `flops.py` (`1,950×` RAM, `2,382×` FLOPs on `chess_v16`)**:
   - Replace dense materialization in `runner/looped.py:55` with CSR/zero-temp sparse matmul (compiled C / `scipy.sparse` optional, since Python `np.add.reduceat` benchmarked `0.5×` on `sudoku L4.W1`!) and add `sparse_count()` in `flops.py` so `chess_v16` isn't falsely refused at `R=100k` (`3.151e12` sparse vs `7.507e15` dense). Also document `sudoku_loop_limit` 12× identical sub-block sharing (`33.4M → 2.79M` stored params!).
3. **`P3` — `NEEDS_VERIFICATION` | Relative-coordinate / cancellation-safe parabolic lifting + active-frontier `run_grid.py`**:
   - Document + fix the verified FP32 collapse of `maze.npz` parabolic lifting at `side=2048` (`target_w=0.2500`), offering centered/relative-coord exact attention that works in FP32 to arbitrary `side`, plus ship the missing active-frontier dirty-neighbor scheduler referenced in the blog for 100K×100K mazes.
4. **`P4` — `NEEDS_VERIFICATION` | Clean trig-residue sparse pruning + exact-$\mathbb{Z}$/Lean-4 certificate + prefix-scan parallelizer**:
   - Audit pruning the `37,278` `< 1e-12` ($\cos(\pi/2)$ / trig residue) sparse entries in `planbench_blocksworld` (`emb.1.val`), `3,058` in `satlib`, and `graphwalks` `emb.4..11`; add a formal pure-`Init` Lean 4 certificate verifying the `maze.npz` $\mathbb{Z}/3\mathbb{Z}$ + $\tau$ induction theorem (`R <= 2D`); and test an `O(log n)` associative prefix-scan execution mode for `parity` / `chains` / `hanoi` (`Wq=Wk=0`).
   - *Bonus hygiene:* flag missing `LICENSE` in sibling repos `ahmedheakl/VQS` and `ahmedheakl/EfficientStream` and `NOASSERTION` in `mbzuai-oryx/Grounded-Self-Evolving-Curriculum`.

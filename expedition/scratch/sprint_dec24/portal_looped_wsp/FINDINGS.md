# FINDINGS — `mbzuai-oryx/LoopedWSP` (Portal 810, `LPI-363`)

- **Scope:** Full `K-11` excavation of `mbzuai-oryx/LoopedWSP` (`main@faa5fa4f`, `gh-pages@af3b3b00`, `PR#1` open `YannisDC`, `PR#3` merged `bingdongni`, `Issue#2` closed, MIT, no `CONTRIBUTING.md`). Strict H4: **zero Claude, zero local CUDA, zero `chabi/`, zero external PRs opened**.
- **Paper & HF:** `arXiv:2612.41432` (Elsayed, Heakl, Shaker, F. Khan, S. Khan); HF `ahmedheakl/LoopedWSP` model (`143` files) & static Space (`137` files).
- **Exact Operators (`29` FP64 networks, `0` quantized):** Norm-free looped block $h \mathrel{+}= \text{Attn}(h) + \text{ReLU}(hW_1+b_1)W_2+b_2$.
  - `maze.npz` (`19,936` tot, `922` nnz): parabolic lifting $(r,c,r^2+c^2)$ ($\beta=100$), $\mathbb{Z}/3\mathbb{Z}$ dist register, $\tau(z)=\text{ReLU}(z)-\text{ReLU}(z-1)$ half-int gates, absorbing fixed point (`11.4x-28.6x` early stop on 30x30).
  - `hanoi`/`checker`: exact-int weights (`25`/`7` uniq), `Wq=Wk=0` uniform causal prefix average. `maze_size_1k` (`928` tot): `ord%7` hash.
  - `sudoku_loop_limit`: 12x identical 5-layer block (`L0.W1==L5.W1`, `33.4M` params). Trig residue: `37,278` entries `<1e-12` in `planbench_blocksworld` `emb.1.val` (`10.35% < eps_f32*max|w|`).
- **Live Verified Bugs / Walls (`CPU-only`, `test_run.py` 3/3 OK):**
  1. `looped.py:98`: crashes on `satlib` `""` (`ValueError` min on empty array, despite `satlib/tokenizer.py:55` `_empty()`).
  2. `looped.py:165`: `--backend torch32` crashes on CPU (`No viable backend for scaled_dot_product_attention`).
  3. `run_grid.py:39`: crashes at `n=129` (`IndexError`, no table-size guard).
  4. `chess_v16`: `looped.py` densifies `1.93 MB` sparse -> `3.765 GB` FP64 (`1,950x`); `flops.py` refuses `R=100k` (`7.507e15 > 5e15` vs `sparse_FL=3.151e12`, **`2,382x`**!). Naive `run.Sparse` (`np.add.reduceat`) is `0.5x` vs dense BLAS on `sudoku L4.W1` -> needs compiled CSR kernel.
  5. `maze.npz` FP32 parabolic lifting **collapses at `side=2048`**: `ds=[0,0,0,0]`, `target_w=0.2500` (onset `s~1448`).
- **Author Graph (top 5):** `ahmedheakl/CASS` (MIT), `ahmedheakl/Guaranteed-Guess` (MIT), `mbzuai-oryx/S2-JEPA` (Apache-2.0), `amshaker/GroupMamba` (MIT), `ahmedheakl/VQS` (no license).
- **Interpose (`2/7` hits + RAG):** `architecture_silicon` (`3`), `optimization_quantization` (`2`); `bayt-al-hikma` = explicit Law-5 null. Seams: `weft#557/#560` (fixed-point rounding + bounded-ball avoiding $O(s^2)$ FP32 wall), `kernels#41/#45/#46` (CSR + prefix-scan for `hanoi`/`parity`/`chains`), `quant#218`/`ML-5` (post-rounding margin), `math0` (pure-`Init` Lean $\mathbb{Z}/3\mathbb{Z}$ + FP32 collapse bound).
- **Top PR Candidates (`SOP-23`, staged not sent):** `P1` 3 crash fixes + tests; `P2` compiled CSR runner + sparse `flops.py` (`2,382x` on `chess_v16`); `P3` relative-coord FP32 fix + active-frontier `run_grid.py`; `P4` trig-residue audit + Lean 4 cert + `O(log n)` prefix scan.
- **Files:** `$HOME/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/{EXCAVATION_REPORT.md,LINK_DAG.md,interpose_result.json}`.

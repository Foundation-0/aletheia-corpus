# Astra Build 18 (`PRODUCTION_SYSTEM`): `Moissanite-Labs/siliquant#153` — `H_a`-Weighted `PC-WSC-W` (`Q4_K` + `Q4_0`) vs Stock `llama.cpp + imatrix` on Full 210-Projection `SmolLM2-135M`

VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: In-place upgrade of Moissanite-Labs/siliquant PR #153 (feat/gguf-pcwsc-bridge) braiding diag(H_a)-weighted Q4_K sub-block scale/min optimization with full off-diagonal Wishart-regularized Cholesky error-feedback (PC-WSC-W Q4_K in portable C11 + Python) AND adding PC-WSC Q4_0 (32-weight blocks) so all 210/210 linear projections of HuggingFaceTB/SmolLM2-135M quantize cleanly; benchmarked head-to-head in live llama.cpp b13171 over 8,192 held-out tokens against both Stock matched + imatrix (232 MB) and Stock Q4_K_S + imatrix (102 MB) with an explicit 3-way ablation isolating weighted scales vs off-diagonal Cholesky vs braided PC-WSC-W.
WHY_FRONTIER_ULTRA: Build 13 proved PC-WSC Q4_K cut SmolLM2-135M KL divergence by 71.0% vs RTN and 64.3% vs stock llama.cpp at 8.3x lower calibration RAM, but stock llama.cpp + imatrix narrowly edged PC-WSC (0.018522 vs 0.019751 nats) because llama.cpp weights its 8-subblock Q4_K scales/mins by diag(H) without off-diagonal Cholesky feedback while PC-WSC used unweighted scales with off-diagonal Cholesky feedback. Combining weighted superblock scale/min search with exact alternating off-diagonal Cholesky H_a compensation in C11 and scaling to all 210 projections (Q4_K + Q4_0) directly tests whether full-Hessian PC-WSC strictly beats llama.cpp + imatrix at identical stock GGUF bytes.
ANTI_ROTE_CONFIRMATION: Zero Lean theorem recodification, zero standalone certificate repos, zero duplicate PRs (updates existing open PR #153 in place); directly upgrades our production zero-template GGUF compiler and rigorously falsifies whether braided weighted-scale + off-diagonal Cholesky PC-WSC strictly outperforms stock llama.cpp + imatrix on a real 30-layer Transformer.

## Context & Hard Resource / Hygiene Rules
- **Target Repo & Clean Worktree:** `[REDACTED_SECRET:unix_home_path]/Projects/siliquant-gguf` on existing open PR branch `feat/gguf-pcwsc-bridge` ([Moissanite-Labs/siliquant#153](https://github.com/Moissanite-Labs/siliquant/pull/153)). Update PR #153 IN PLACE — do NOT open a new PR!
- **Hardware & Memory:** CPU-only (`CUDA_VISIBLE_DEVICES=""` — local RTX 3080 has Xid 119, NEVER touch CUDA!), `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=2`, peak RAM strictly `< 1.5 GiB`! Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`.
- **Zero Weights in Git (`WEIGHTS=0`):** Store temporary `SmolLM2-135M` checkpoint, `.gguf` files, and `llama.cpp` binaries strictly in `/tmp/siliquant_b18_work/` (isolated from any other build's `/tmp` dir!). Delete `/tmp/siliquant_b18_work/` before finishing! NEVER commit model weights, `.gguf`, `.safetensors`, or `.so` binaries!
- **Hygiene:** Zero `__pycache__` committed, zero `/home/<user>` paths, zero secrets, zero bare `assert`s in production code (`-O` safe), zero internal workflow IDs, natural technical prose in PR/docs/comments.
- **Inspect Existing PR #153 First:** Read `siliquant/gguf/q4k.c`, `siliquant/gguf/q4k.py`, `siliquant/gguf/convert.py`, `siliquant/gguf/hf_export.py`, and `siliquant/gguf/calibrate.py` so every upgrade extends Build 4 & Build 13 cleanly with zero regressions!

## Core Algorithmic & Engineering Deliverables

### 1. Braided `PC-WSC-W Q4_K`: `diag(H_a)`-Weighted Sub-Block Scale/Min Fitting + Off-Diagonal Cholesky Error-Feedback (C11 + Python)
Upgrade `siliquant/gguf/q4k.c` and `siliquant/gguf/q4k.py` (keeping byte-exact Python/C11 parity and bit-exact stock `Q4_K` `144 B/256` GGUF format!) to implement **`PC-WSC-W Q4_K`**:
- **Step A (Weighted Sub-Block Scale/Min Search):** For each 256-weight super-block (8 sub-blocks of 32 weights) and regularized Hessian block $H_a = H + a \frac{\mathrm{tr}(H)}{K} I$, use the exact channel importance weights $w_j = (H_a)_{j,j}$ (matching `llama.cpp`'s `make_qkx3_quants` weighted least-squares principle!) to optimize the 8 sub-block scales & mins and quantized 6-bit `(scales, mins)` + FP16 `(d, dmin)`.
- **Step B (Full Off-Diagonal Cholesky $H_a$ Error-Feedback):** Compute the Cholesky factor $L$ of $H_a$ (or exact inverse-Cholesky order) and quantize the 256 weights onto the Step-A sub-block affine grid with full off-diagonal Cholesky error compensation — strictly minimizing the true coupled quadratic loss $\Delta w^\top H_a \Delta w$!
- **Step C (Monotone Alternating Refinement, 1–2 Passes):** Optionally perform 1–2 fast coordinate-refinement iterations re-fitting `(d, dmin, scales, mins)` (weighted by `H_a`) and re-running Cholesky rounding, **accepting an update ONLY when exact $\Delta w^\top H_a \Delta w$ strictly decreases** (monotone guarantee — mathematically impossible to degrade over Step A or pure Cholesky!).
- Verify exact bit-for-bit Python/C11 parity (`0` mismatches) and strict C11 `-O3 -Wall -Wextra -Werror -pedantic` + ASan/UBSan cleanliness, and report exact C11 pack/decode `Mparams/s`!

### 2. `PC-WSC Q4_0` (`18 B/32`) for Non-256-Aligned Projections + Exact Full-Model `Q4_K + Q4_0` Export
- Implement `PC-WSC-W Q4_0` (`32`-weight blocks, `18 B/32`, weighted FP16 scale `d` + full off-diagonal Cholesky `H_a` error-feedback over `32 × 32` or full-row `H_a`!) in Python + C11 (verified bit-exact against `llama.cpp b13171`'s `dequantize_row_q4_0`!).
- Wire cleanly into `siliquant/gguf/hf_export.py` / `convert.py` so models whose `hidden_size` is a multiple of `32` but not `256` (like `SmolLM2-135M` `hidden_size = 576`!) automatically quantize all 256-aligned projections (`ffn_down`) with `PC-WSC-W Q4_K` AND all 32-aligned projections (`q/k/v/o/gate/up`) with `PC-WSC-W Q4_0` (or match the exact tensor-type table of `llama.cpp Q4_K_S` / `Q4_0` for apples-to-apples byte-matched comparison!).

### 3. Head-to-Head Live `llama.cpp b13171` Showdown on Real `HuggingFaceTB/SmolLM2-135M` (`8,192` Held-Out Tokens)
Re-use the exact same disjoint calibration (`512` Frankenstein tokens / random-vocab seed 42) and held-out evaluation corpus (`16 × 512` Alice tokens = `4,080` scored predictions) from Build 13 in live `llama.cpp b13171` on CPU:
- **Track A — Exact 3-Way Ablation on the 30 `ffn_down` `Q4_K` Projections (Matched `232,731,008` bytes):**
  1. `RTN Q4_K` (baseline)
  2. `Diag-Weighted Q4_K ONLY` (`diag(H_a)` scale/min fitting, NO off-diagonal Cholesky — isolates the `imatrix` half!)
  3. `PC-WSC Unweighted Q4_K ONLY` (Build 13 unweighted scales + off-diagonal Cholesky — isolates the Cholesky half!)
  4. **`PC-WSC-W Q4_K` (BRAIDED: `diag(H_a)` weighted scales + full off-diagonal Cholesky `H_a` + monotone refinement — both text cal & random-vocab cal!)**
  5. **`Stock matched + imatrix`** (live `llama.cpp b13171` external gold standard!)
- **Track B — Full All-210-Projections Real-Size Compression (`~90–102 MB`, `~5.4–6.1` file bpw):**
  Compare at matched/explicitly reported exact file bytes & tensor-type maps:
  1. `Stock Q4_0` and `Stock Q4_0 + imatrix` (exact 210-projection `Q4_0` mix — or exact matched mix!)
  2. `Stock Q4_K_S` (`102,038,912` B) and **`Stock Q4_K_S + imatrix`** (`102,039,104` B)
  3. **`SiliQuant Full-Model RTN (Q4_K + Q4_0)`** (exact same tensor types as Arm 4!)
  4. **`SiliQuant Full-Model PC-WSC-W (Q4_K + Q4_0, text cal & random-vocab cal)`** — AND if `llama.cpp Q4_K_S` leaves `token_embd`/`v_proj` at `Q4_0`/`Q5_0`/`Q6_K`, test an **exact tensor-type-matched comparison** so zero confounding comes from embedding or `v_proj` bit-width!
- **Exact Metrics & Honest Kill Gate (Laws 3 & 4):**
  Report exact Bytes, File bpw, Held-Out PPL, KL vs FP16 (nats), Top-1 agreement (%), Eval tok/s, conversion wall time, and peak RSS (`< 1.5 GiB`) for EVERY arm!
  - Declare **`WIN vs llama.cpp + imatrix`** ONLY on tracks where `PC-WSC-W` strictly beats `Stock + imatrix` on BOTH held-out PPL AND KL at equal-or-smaller bytes (and identical tensor types)!
  - If `Stock + imatrix` ties or beats `PC-WSC-W` on any track, report the exact margin honestly and diagnose why (e.g., whether off-diagonal Cholesky adds genuine value on top of `diag(H_a)` weighted scales or saturates at 4-bit!).

## Verification, Documentation & Shipping Checklist
1. Save reproducible benchmark scripts & compact JSON/markdown results in repo (`WEIGHTS=0`, zero binaries!). Update `docs/gguf.md` with the clean 3-way ablation and full-model `PC-WSC-W` vs `llama.cpp + imatrix` numbers.
2. Run ALL package + integration + legacy CPU tests across ALL 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), plus C11 `-O3 -Wall -Wextra -Werror -pedantic` and ASan/UBSan.
3. Run `aletheia audit-check` + safety scan on all PR files (confirm `0` secrets, `0` host paths, `0` bare assertions, `0` bytecode caches, `WEIGHTS=0`).
4. Clean up `/tmp/siliquant_b18_work/` completely.
5. Push cleanly to existing `origin/feat/gguf-pcwsc-bridge` (updating **PR #153** in place), post a concise natural technical update comment on PR #153 with the 3-way ablation & full-model `llama.cpp + imatrix` showdown table, and verify **ALL GitHub CI checks (including CodeQL) PASS**!
6. Write a concise `<= 30`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B18_SILIQUANT_BEAT_IMATRIX_DEC12.md` with PR #153 URL, new commit SHA, CI run URL, Track A 3-way ablation table vs `Stock matched + imatrix`, Track B full 210-projection table vs `Stock Q4_K_S + imatrix` / `Q4_0 + imatrix`, C11 pack/decode speed, peak RSS, and verification pass summary.

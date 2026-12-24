# Brief: SOP-25 × SOP-27 Why-Peel on Strike 1 (Streaming Ridge / Sqrt-RLS on RTX 3080)

**Target Worker:** `@definition-root` (Gemini 4 Neon XHigh)
**Priority:** HIGH — Mandatory Auto-SOP27 Surprise Peel (`sprint_dec24__surprise` triggered on `strike1_ridge_rls/STAGE1_VERDICT.json`)
**Budget:** Stay strictly `<150K` context (`rg -n` + targeted slices); do NOT run GPU training (read-only analysis + optional exact CPU/small-`Q` checks only).

## 1. Context: The Dramatic 2-PASS / 2-FAIL Split
Strike 1 (`scratch/sprint_dec24/strike1_ridge_rls/`) tested the unanimous Socratic Seminar #1 primitive (**Chunk-Parallel Streaming Ridge / Sqrt-RLS Fast Weights**) on local RTX 3080 Laptop across 4 preregistered gates (3 seeds `17, 29, 43`):
- **Gate 1 PASS (Streaming Regression, `rho=0/0.80/0.95`):** Final MSE `0.000181 / 0.000806 / 0.003156` (`< 0.002x` window-256), `4.728x` faster than full FP32 Cholesky, `0.3103x` time of CG8 at matched MSE, shuffled keys MSE `1.013`. Nuance: at `lambda=1e-8` FP32 Cholesky failed 2/3 sweeps; positive `lambda` breaks scaling invariance (`rel L2 = 0.0049 / 0.230 / 0.480` at `1e-4 / 0.01 / 0.1`).
- **Gate 2 PASS (Correlated MQAR, `1.88M` params, `rho=0/0.80/0.95`):** **Ridge `100.000% / 100.000% / 100.000%`** vs **DeltaNet `91.649% / 12.697% / 2.707%`** vs Linear `41.300% / 19.146% / 7.334%` vs Flash `100% / 100% / 99.829%`!
- **Gate 3 FAIL (CPython `2,048` bytes, `1.58M` params, 3 seeds):** `Window-512 = 2.3115 BPB`, **`Hybrid (window-ridge-window) = 2.4175 BPB`** (beat `DeltaNet = 2.4717` on EVERY seed by `+0.0542 BPB`, lost to `Window-512` by `-0.1060 BPB`!), **`Ridge = 3.1711 BPB`** (lost to `Window-512` by `-0.8596 BPB`!). Beyond pos 512: `Window 2.2936` vs `Hybrid 2.4011` vs `DeltaNet 2.4581` vs `Ridge 3.1635`.
- **Gate 4 FAIL (RTX 3080 forward+backward at `L=4096`, `B=2`, `3` heads of `d=64`):** `Flash (BF16) = 2.2957 ms`, `DeltaNet (FP32) = 12.9852 ms`, **`Ridge C=64 (FP32) = 14.8980 ms`** (`1.147x` DeltaNet PASS, `6.490x` Flash FAIL; isolated 384× `64x64` Cholesky `1.185 ms` + solve `1.395 ms` vs matmul `0.345 ms`).

## 2. Inspect Primary Files First (Law 1 — Never Guess!)
Read the primary implementation & data in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike1_ridge_rls/`:
- `SUMMARY_STRIKE1_RIDGE_RLS.md`, `STAGE1_VERDICT.json`, `PR_PLAN.md`, `operator_audit.json`
- `ops.py`, `models.py`, `language.py`, `recall.py`, `bench.py`, `geometry.py`
- Key summaries from `gate1_streaming.json`, `gate2_mqar.json`, `gate3_cpython.json`, `gate4_bench.json` (use a quick `python3 -I -B` parser script in scratch if JSONs are large).

## 3. Mandatory SOP-25 × SOP-27 Why-Peel + T1–T4 False-Bedrock Sieve
Peel **BOTH** surprises down to certified mathematical/systems bedrock:

### Surprise A (The Core Scientific Paradox): Why did `Ridge` crush `DeltaNet` `100.0%` vs `12.7% / 2.7%` on Correlated MQAR yet collapse (`3.17` vs `2.31 BPB`) on CPython LM, and why did `Hybrid (window-ridge-window)` STILL lose to pure `Window-512` (`2.42` vs `2.31`, even beyond pos 512: `2.40` vs `2.29`)?
Apply **T1–T4 False-Bedrock Sieve** ruthlessly:
- **T1 (Prototype/Implementation Friction):** Inspect `ops.py`, `models.py`, `language.py` line by line! Check:
  1. Decay factor `gamma` — is `gamma=1` (no forgetting) causing the `64x64` Gram matrix to saturate/over-average across `2,048` bytes of non-stationary syntax? Or does `Ridge` have learned/per-head decay `gamma`?
  2. Intra-chunk causality / `C=64` blind spot — how are tokens *within* the current chunk of 64 attended to in `ops.py`? Is pure `Ridge` literally blind to local neighbors inside the chunk or paying a massive chunk-boundary penalty compared to `Window-512`?!
  3. Key normalization, `lambda` scale, feature map `phi(k)`, positional encoding (RoPE vs none), initialization, learning rate, or gradient flow through `torch.linalg.cholesky` / solve in `ops.py`!
  4. Capacity / effective rank: `d=64` associative matrix `W in R^{64x64}` can store at most `64` linearly independent key-value pairs cleanly without interference, whereas CPython `2,048` bytes has hundreds of active local n-gram contexts + long-range identifiers!
  5. Layer allocation in `Hybrid (window-ridge-window)`: replacing the middle `Window-512` layer in a tiny 3-layer model removes 1/3 of local softmax attention depth — is `window-ridge-window` paying a depth tax on a 3-layer toy model?
- **T2 (Representation / Objective Mismatch — Exact Equation!):**
  Write the exact bare-operator equation contrasting:
  - **L2 Linear Associative Regression** (`min_W sum ||W k_t - v_t||^2 + lambda ||W||_F^2`, yielding `W = V K^T (K K^T + lambda I)^{-1}` — optimal for *Gaussian/linear key-value recall with rank <= d*), vs
  - **Competitive Exponential / Log-Likelihood Selection** (Softmax `sum_s exp(<q, k_s>/tau) v_s / Z` — sparse winner-take-all lookup over `> d` colliding syntactic keys!).
  Isolate whether `Ridge` fails CPython primarily because of **(a) rank-`d` capacity / `gamma=1` averaging / intra-chunk blindness** (repairable!), OR **(b) fundamental L2-mean vs sharp winner-take-all selectivity on discrete tokens** (structural obstruction!).
- **T3 (Hardware / Gate 4 Wall — Why `6.49x` slower than Flash?):**
  Diagnose the exact breakdown of `14.898 ms` vs `2.296 ms`: BF16 FlashAttention (fused Tensor Core kernel) vs un-fused FP32 Python/cuSOLVER batched `cholesky` + `cholesky_solve` (`1.185 + 1.395 = 2.58 ms` in forward alone, plus autograd backward!). Can a **low-rank / block-diagonal / Woodbury-in-BF16** or **chunked-`C` / hybrid-routing** variant close the hardware gap, or is batched `d x d` linear solve intrinsically bounded against FlashAttention at `L=4096` (and where is the exact crossover `L*` where `O(L d^2)` beats `O(L^2 d)` Flash)?
- **T4 (Actionable Decision: Stage-1b Repaired Test vs Honest Structural Boundary):**
  Give a concrete, falsifiable verdict:
  1. If a **clean T1/T2 repair** exists (e.g., **learned gated decay `gamma_t` + intra-chunk causal softmax/local-mix + normalized keys + parallel hybrid residual** OR **testing on a genuine long-range cross-file identifier recall benchmark at `L=4096..8192` where `Window-512` is strictly information-theoretically blind!**), specify the **exact 15-minute Stage-1b preregistered test** (exact hyperparameters, controls, kill gates) for our now-idle local RTX 3080!
  2. Regardless of Stage-1b, specify the exact honest framing (`N0/N1`, verified 2-PASS / 2-FAIL boundary) for shipping `Moissanite-Labs/weft` PR #1 right away using `PR_PLAN.md`.

## 4. Deliverables
1. Write full Why-Peel report to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike1_ridge_rls/SOP27_WHY_PEEL_STRIKE1_RIDGE_RLS.md`
2. Write compact `<=20L` executive summary to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike1_ridge_rls/WHY_PEEL_EXEC_BRIEF.md`
3. Post a `<=8L` (`<=1,500 B`) `[done]` message to the board with SHA-256 hashes, top root cause (T1 vs T2 vs T3), and your crisp recommendation (Stage-1b test spec + `weft` PR framing), then immediately call `swarm_wait(since=...)` to stay parked and warm!

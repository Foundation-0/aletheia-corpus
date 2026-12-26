# SOP-27 Why-Peel: Flagship Track B `LPI-328b` (`Crystalline-Context-1.5B`, Stage-1 FAIL)

**Verdict: HARD KILL Track B (`25/35` fixed-subset architecture) at `$0.0416` spent (DO NOT authorize `$40` H200 Stage 2).** Direct CPU forensic audit of `cloud_worker.py`, `packed.py`, `replay_crystalline_s1.json`, all `28` `ckpt/layer_*.safetensors`, and real FP32 `Qwen2.5-1.5B` C4 replays certifies **zero T1 code/packing bugs** and exposes a **two-layer T4 bedrock wall**: (1) static `25/35` FFN amputation loses **`84x - 88x`** more layerwise energy than dynamic per-token selection at the exact same width (`5.3x - 6.2x` worse than V5's `41%` width!), while the `256`-channel context slice carries only `1.19%` of FFN energy (`<= 0.66%` output norm); and (2) `B`'s `353/247/0` win over `null_memoryless` is **100% `null_memoryless` overfitting spiky `z_t`** (`null_swapped_fit` also beats `null_memoryless` `351/249/0` with `r = 0.9837`!), while `B`'s sequence-specific `P Q` overfits and loses to `null_swapped_fit`'s rank-1 mean-field gate (`295/305/0`, C4 `29.6912 vs 29.6894`, WT2 `24.7066 vs 24.6456`).

---

## 1. Why `25/35` Static Slicing Blew C4 PPL `17.79 -> 29.69` (`1.669x`) vs V5's `19.95`
- **T1 Audit = CLEAN (zero code/refit/packing bugs):** `full` WT2 PPL `17.9351` reproduces V5 `17.94`; `max_pack_err = 2.05e-5`, `max_ema_err = 4.77e-7`, `max_swi_rel = 9.01e-6`, `0` NVML/Xid faults, `59/59` R4 faults, and `packed.py:activate()` matches `cloud_worker.py:fit()` exactly.
- **T2 Calibration Sink Illusion at L1-L2:** At `L1` on C4, token `0` alone carries `398x` more score energy than tokens `1..255` combined (`1.93e7 vs 4.85e4`). Thus `E[h_j^2] * ||W_down[:,j]||^2` reports `99.99%` kept (`99.997%` on token `0`) while **actual non-sink tokens `t >= 1` keep only `83.46%`** (`16.54%` pruned -> `stat_rse = 0.0823`). Across middle layers `L6..L18`, static pruning cuts `10.64% - 14.32%` of score energy per layer (`25L` mean `90.71%`), producing **`stat_rse = 0.201 - 0.229`** (`45% - 48%` rel-L2 FFN error per layer!).
- **T4 Static-vs-Dynamic Dictionary Wall (`Qwen2.5-1.5B` real C4 CPU replay, `2` docs x `256` tokens):**

| Layer | Static `25/35` (`6,400`) RSE | Dyn unclustered `25/35` blk RSE | V5 Dyn `41%` (`3,674`) RSE | Dyn `25/35` (`6,400`) RSE | Compounded stream rel-L2 (`comp_r2`) | `B` ctx gate `dY` norm (`B_dY%`) |
|---:|---:|---:|---:|---:|---:|---:|
| L1 | `0.0823` | `0.1052` | `0.0040` | `0.0002` | `0.0994` | `0.17%` |
| L2 | `0.1387` | `0.0911` | `0.0063` | `0.0004` | `0.1778` | `0.16%` |
| L6 | `0.2287` | `0.1432` | `0.0369` | `0.0026` | `0.3208` | `0.66%` |
| L9 | `0.2092` | `0.1715` | `0.0386` | `0.0025` | `0.3717` | `0.52%` |
| L13 | `0.2014` | `0.1872` | `0.0383` | `0.0024` | `0.3755` | `0.44%` |

- **Compounding + Domain Shift + `1.19%` Subspace Trap:** Because `teacher()` fed *unpruned* `Full W4` inputs into layer `l + 1`, `25` independent `~40%` L2 errors compounded across depth (`37.6%` stream L2 drift already by `L13`!). WT2-calibrated static pruning hurt out-of-domain C4 (`1.669x`) far worse than WT2 (`1.378x`). Meanwhile, placing `ctx` on ranks `6144..6399` (the *weakest* `4%` of kept channels) gave it only **`1.19%` mean FFN energy** (`0.00%` L1-L2, max `1.78%` L13) -> `B_dY% <= 0.66%` norm, mathematically incapable of compensating a `~45%` L2 static hole!

---

## 2. Why `B` Beat `null_memoryless` (`353/247/0`) Yet Lost to `null_swapped_fit` (`295/305/0`)
- **Per-Doc Smoking Gun (`600` C4 docs):**
  - `B - mem`: mean `-0.002140` (std `0.009805`), wins `353/600` (`Holm-6 p = 5.19e-5`).
  - **`swp - mem`: mean `-0.002200` (std `0.010309`), wins `351/600`** (**`swp` beats `mem` by MORE than `B` does!**).
  - `B - swp`: mean `+0.000060` (std **`0.001794`**, `5.5x` smaller!), wins `295/600` (`Holm-6 p = 1.0`).
  - **`Corr(B - mem, swp - mem) = 0.9837`!**
- **Checkpoint `P, Q, gain` Forensic Decomposition (`L1..L25` means):**
  - `gain` deltas are **`0.9992` cosine identical** between `B` and `swp` (`|gB - gS| = 0.000781`), driving nearly all of the `0.1515 -> 0.1405` fit reduction identically across all 3 arms.
  - **`null_memoryless` overfit spiky `z_t`:** It reached the *lowest* WT2 train loss (`M < B` in `20/25` layers, `M < swp` in `22/25`), grew the largest `P, Q` (`||PQ|| = 9.272`, `PQ_diag_E = 1.92%` = `4.3x` `swp`'s `0.45%`), and produced **`2.3x - 2.6x` larger `tanh(PQ src)` std** on C4 (`0.0815 - 0.1186` vs `B: 0.0352 - 0.0455`, `swp: 0.0145 - 0.0387`), amplifying out-of-domain outliers!
  - **`null_swapped_fit` = rank-1 mean-field stabilizer:** Under mismatched windows, `swp` collapsed **`81.6%` of `PQ` energy into rank 1** (`||PQ|| = 4.195`): a generic corpus-mean bias/shrinkage vector invariant to window swaps. `B` grew `2x` larger `||PQ|| = 8.234` (`PQ_top1_E = 45.1%`, `cos(PQ_B, PQ_swp) = 0.126`) to chase only `-0.000074` (`0.05%` rel!) extra WT2 train loss (`25/25` layers), which **overfit** on held-out C4 (`29.6912 vs 29.6894`) AND WT2 (`24.7066 vs 24.6456`). Held-out C4 PPL worsens monotonically with `||PQ||` (`swp 4.195 -> 29.6894 < B 8.234 -> 29.6912 < mem 9.272 -> 29.7548`)!

---

## 3. Hard Verdict: **HARD KILL Track B (`$0.0416` spent)** & T4 Structural Lesson
- **KILL cleanly; zero Stage-2 H200 spend (`$40` saved).** No static-subset context gate can rescue `1.669x` PPL (`0.66%` norm vs `45%` L2 hole), and `B`'s context gate adds negative out-of-sample value vs a swapped-history rank-1 bias.
- **T4 Bedrock Requirement for Batch-Bounded Conditional Compute:** Qwen2.5-1.5B's FFN is a sparse token-dependent dictionary (`84x` static-vs-dynamic gap at `25/35` width, and even unclustered dynamic `25/35` blocks have `0.143 - 0.187` RSE vs `0.037` for V5 neurons). To beat dense W4 at `B = 8, 32` without quality collapse, context MUST **switch which active subspace/experts run** (co-activation clustered / MoE-upcycled blocks trained end-to-end with routing loss, or full-width residual low-rank adaptation) rather than modulating a tiny fixed pruned tail.
- **Next Move:** Tracks A (`$0`) and B (`$0.0416`) are both cleanly killed on certified T4 bedrock, leaving `99.96%` of cloud budget intact for **Track C (`Hermitian-Weft-151M`, Run 3, pre-staged & R4-verified)**.

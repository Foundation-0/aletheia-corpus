# ASTRA-32-GPU: Equilibrium-Only Shift-Invariant Local Window (`C+G-NL4`) on Frozen Unified ComplexSpinor Core

**Working directory:** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra32_gpu_eq_window_nl4/`
**Target report:** `ASTRA32_GPU_REPORT.md`
**Hardware:** Single NVIDIA RTX 3080 Laptop GPU (`8 GiB` VRAM), `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.

## 1. Scientific Foundation (Two Replicated Empirical Laws from ASTRA-30 & ASTRA-31)

Across `ASTRA-30-GPU` and `ASTRA-31-GPU`, two sharp empirical laws replicated cleanly across every cell and every seed:
1. **Feature Purity Law (10/10 cells in BOTH studies):** Removing static `bare` byte embeddings and using **Equilibrium-only** Galilean-detrended spinor states $\mathbf{v}_t = \mathbf{s}^{(K)}_t - \bar{\mathbf{s}}^{(K)}_{t,8}$ improved held-out unseen-entity retrieval on **all 10/10 cells** (`+4.71 pp` in the 3-word window: `87.88% -> 92.59%`; `+7.94 pp` in the bidirectional GRU: `69.13% -> 77.07%`).
2. **Shift-Invariant Local Window Beats Clause Recurrence (`+15.52 pp`):** The `16,729`-param **Equilibrium 3-word window** (`w_{i-1}, w_i, w_{i+1}`) scored **`7,111/7,680` (`92.59%`)** overall (`94.92%` on seed `24043`, `94.14%` on seed `24089`, `97.53% / 97.79%` passive, `0` role swaps, `0` online/bulk mismatches), crushing the clause-bidirectional GRU (`77.07%`, `11` online/bulk truncation mismatches).
3. **Why the Equilibrium 3-Word Window Only Missed `10/10 >= 90%` by `2.1–3.8 pp`:**
   - It passed `7/10` cells already (`one` `93.0%/96.7%`, `overwrite` `94.8%/94.5%`, `passive` `97.5%/97.8%`, `8192 two` `91.15%`), missing `90%` only on `4096 two` (`87.9%`), `4096 three` (`86.3%`), and `8192 three` (`86.2%`).
   - Root cause: in active clauses like `"For {x}, {y} now serves as a {r}."`, `{x}` is 2–3 words away from `"now serves"`, just outside a 3-word radius `r=1`, AND seed `24017` (`88.71%` vs `94.92%/94.14%` on seeds `24043/24089`) suffered variance from a single unregularized projection without feature normalization or multi-offset local context!

**The Surgical Hypothesis (`C+G-NL4`, Equilibrium-Only Shift-Invariant 5-Word Local Window):**
- **ZERO `bare` embeddings** (Equilibrium-only detrended spinor states $\mathbf{v}_t$),
- **ZERO sequential recurrence** (100% shift-invariant, 0 boundary-truncation drift, 0 online/bulk mismatches!),
- **Wider shift-invariant local window `r=2` (`5 words`: `w_{i-2}, w_{i-1}, w_i, w_{i+1}, w_{i+2}`)** with shared per-word equilibrium projection (`256 -> 24`, L2-normalized per word) feeding a `120 -> 128 -> 6` MLP (`<= 24,000` FP32 params total, `0 B` added to frozen core `C`!), trained with clean cosine LR + light projection weight decay + mild word-neighbor dropout (0.10) on the exact same 4,096 synthetic clauses (strictly disjoint training vs held-out names, zero dictionary/regex cheating!).
- **Directly compare `r=2` (5-word Equilibrium window, primary `C+G-NL4`) against `r=1` (3-word Equilibrium window from ASTRA-30/31), `r=0` (Isolated Equilibrium), and `r=2 Bare+Equilibrium`!**

## 2. Exact Preregistration (`PREREGISTRATION.json` + `PREREGISTRATION.sha256` BEFORE GPU WORK)

- Import the exact read-only `ASTRA-28`/`ASTRA-30` frozen `A` and `C` FP32 cores for seeds `24017`, `24043`, `24089` (verify exact FP32 SHA-256 digests).
- Reproduce the exact `7,680` held-out prompts from `ASTRA-30`/`ASTRA-31` byte for byte (`prose.py` + `test_words.py` whole-word & `Bria`/`Briar` safety verified pre-GPU).
- **Strict zero-cheating constraint:** ZERO entity/relation dictionaries or template regexes at inference; `0 B` added to core `C`; total external router strictly `<= 25,000` FP32 parameters (`< 1.15%` of core `C`).
- Seal `PREREGISTRATION.json` and `PREREGISTRATION.sha256` BEFORE touching the GPU!

## 3. All 6 Preregistered Gates (Target: Clean `6/6 PASS`, Ship-Ready for `Moissanite-Labs/kernels`!)

- **`G1` (Selective Scan-Only Checkpointing, $T=8,192$, `3/3` seeds):**
  - Fresh `128`-step timed comparison (`B=1, T=8,192`, `A` vs `C` vs `C-selckpt`, randomized arm order per seed).
  - PASS iff `C-selckpt` strictly beats Flash `A` on ALL 3 metrics (`ms/step`, `Peak MiB`, `tok/J`) on ALL 3 seeds, with `0.0` max loss diff across all `384` paired updates and identical final FP32 parameter SHA-256 vs `C`.
- **`G2` (Held-Out Natural-English Multi-Hop + Overwrite + Passive Retrieval, `10/10` cells `>= 90.0%`):**
  - ALL `10/10` cells (`{one, two, three, overwrite, passive} × {4096, 8192}`, `768` prompts/cell across 3 seeds = `7,680` total) reach **`>= 90.0%` (`>= 692/768`)**,
  - Margin `>= +75.0 pp` (`>= 576/768`) over BOTH Flash `A` and bare `C` in every cell,
  - Scrambled-target null `<= 10.0%` (`<= 76/768`) in every cell,
  - `240/240` exact causal-cut tests (`0.0` max FP32 logit diff, exact SHA-256 match).
- **`G3` (Single Unified Checkpoint, `3/3` seeds):**
  - `64` pinned `8,192`-byte WikiText-2 test windows/seed: `C+G-NL4` beats `A` on `3/3` seeds, stays within `<= 0.005` nats/byte of bare `C`, and commits **`0` false byte overrides** across `1,572,864` positions.
  - `768/768` exact mod-32 phase trajectories at $T=4,096$ vs `0/768` for `A`.
- **`G4` (CUDA-Graphed Serving at $T=8,192$, $B \in \{1, 8, 32, 64, 128\}$):**
  - `12/12` required `B in {8, 32, 64, 128} × 3 seeds` comparisons strictly beat Flash `A` on ALL 3 metrics (`tok/s`, `Peak MiB`, `tok/J`), AND **`0` mismatches** between online serving and bulk inference!
- **`G5` (Causal Context + Feature + Temporal Ablations):**
  - Same frozen core `C`, same `7,680` prompts, same training budget:
    1. `C+G-NL4` (`r=2` 5-word Equilibrium) beats `r=0` (`Isolated` Equilibrium) by `>= +10.0 pp` on all `6/6` two-hop, three-hop, and passive cells.
    2. `C+G-NL4` (`r=2` Equilibrium-only) beats `r=2` `Bare-only` on all `10/10` cells AND beats `r=2` `Bare+Equilibrium` overall (testing the Feature Purity Law at `r=2`!).
    3. Direct head-to-head vs `r=1` (3-word Equilibrium window): report exact cell-by-cell delta (PASS requires `C+G-NL4` >= `r=1` overall, or strictly better on multi-hop!).
    4. Temporal overwrite: `first`-write collapses to `<= 15.0%` (`<= 115/768`) with `>= 85.0%` (`>= 653/768`) stale-value returns at both $T=4,096$ and $T=8,192$.
- **`G6` (Zero-Float Stdlib Audit + Mutation Suite + `3× R4`):**
  - Pure-stdlib zero-float `verify_audit.py` + `mutations.py` (`>= 2,000` targeted semantic + integrity mutations, `100%` killed, `0` survivors) + `run_r4.py` (`-I -B`, `-I -O -B`, `-I -B -W error` byte-identical on BOTH `verify_audit.py` and `mutations.py`) + `SHA256SUMS` + `SERVING_NL4.svg`.

## 4. Strict Host Guard, Cleanup & Ship-Ready Hygiene

- Sequential GPU workers ONLY (1 at a time!), `--min-mem-gib 8`, `< 6.5 GiB` peak CUDA VRAM, `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` verified after every worker.
- ZERO `/home/<user>` paths, ZERO internal workflow IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`), ZERO model/CLI/vendor names inside `ASTRA32_GPU_REPORT.md` or any audit scripts!
- Report every gate and ablation with complete honesty — never move a threshold after seeing test results.

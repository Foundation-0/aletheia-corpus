# Auto-SOP25 × SOP27 Why-Peel: Strike 1b (Multi-Scale Decay vs NoPE Reversal + Hybrid Seed Variance + Boundary128 Latency)

You are an independent adversarial auditor running **SOP-25 (Expectation-Mismatch Inversion) + SOP-27 (Recursive "Why?" Peeling with T1–T4 Sieve)** on the completed NVIDIA L4 Cloud GPU experiment:
- Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike1b_ridge_repair/`
- Inspect `SUMMARY_STRIKE1B_RIDGE_REPAIR.md`, `STAGE1B_VERDICT.json`, `protocol.md`, and the exact model/benchmark code inside `strike1b_ridge_repair/` (read-only! Do NOT edit existing files or run GPU jobs).

## The Four Expectation Mismatches to Peel
1. **Massive Reversal on G1b-1 (RoPE vs NoPE):**
   - Earlier Strike 1 Why-Peel hypothesized that `models.py:48` applying RoPE before `ridge()` scrambled distant pairs and hurt BPB.
   - **Empirical L4 result (3 seeds `17/29/43`, 2,048 ctx):**
     - Historical Strike 1 pure ridge: `3.171 BPB`
     - **Multi-scale decay ALONE (KEEPING RoPE!)**: `2.75819 / 2.79837 / 2.68451` (**`2.7470 BPB` mean, `-0.424 BPB` gain**, clearing `2.770` on 2/3 seeds!)
     - **NoPE ALONE**: `3.51503 / 3.51507 / 3.50935` (**`3.5132 BPB` — `+0.766 BPB` WORSE than decay+RoPE!**)
     - **Combined (Decay + NoPE)**: `3.27956 / 3.30448 / 3.29084` (**`3.2916 BPB`** — NoPE actively poisoned the winning multi-scale decay fix on every seed!)
   - **Peel:** Inspect the exact ridge/RoPE/NoPE implementation (`file:line`). Why did pure ridge *need* RoPE so badly (`-0.766 BPB`)? Is RoPE providing essential local relative-position indexing / phase-orthogonality for the short-decay heads (`gamma_h=0.25`, 64-tok half-life) when there is no other positional encoding in pure ridge (T1/T2)? What happens in the **hybrid** (where sliding window has RoPE, while the ridge branch had NoPE)?
2. **G1b-2 Hybrid CPython Seed Split (`+0.079` win on Seed 29 vs `-0.008 / -0.011` loss on Seeds 17/43):**
   - Look closely at the Window-512 vs Hybrid numbers:
     - Seed 17: Window `2.4569` vs Hybrid `2.4652` (`-0.0084`)
     - Seed 29: Window `2.4928` vs Hybrid `2.4161` (`+0.0767`, and `+0.0794` past 512!)
     - Seed 43: Window `2.3915` vs Hybrid `2.4029` (`-0.0114`)
   - **Peel:** Check training loss curves / grad norms / gate values / LR schedule / data batch order in `strike1b_ridge_repair/` logs! Why did Window-512 degrade on Seed 29 (`2.4928` vs `2.3915`) while Hybrid stayed tight (`2.4029–2.4652`), AND did putting **NoPE** on the Hybrid's ridge branch also hurt Seeds 17 & 43 (or was it a gate-init / training-step / cross-tile reset issue where `3,927 / 5,280` identifier repeats still cross 4,096-byte tile resets)?
3. **G1b-3 Correlated Recall CRUSH (`99.49%` vs `0.39%` Window / `0.86%` DeltaNet, shuffled null `0.43%`):**
   - Confirm how the Hybrid's ridge branch solved 48 correlated identifiers (`cos=0.80`, queries at `2,049–4,095`) at `99.49%` even WITH NoPE! Does that prove **content-addressed distant retrieval wants NoPE (slow head `gamma=0.96`) while local LM modeling wants RoPE (fast heads `gamma=0.25, 0.70`)** — i.e., **head-split RoPE (RoPE on fast heads, NoPE on slow long-range memory head)**?!
4. **G1b-4 Latency (`Boundary128` cut Ridge from `22.1 ms -> 6.27 ms` at `L=8192` — `3.5x` faster than Ridge64 & `3.8x` faster than DeltaNet, yet `1.55–1.77x` Flash vs `1.35x` target):**
   - Break down where the remaining `6.27 ms` (at `8192`) and `4.01 ms` (at `4096`, `3.85x` Flash) went in code (`file:line`): is it Python loop over `L/C=64` chunks, un-fused small batched `torch.linalg.solve`, or FP32 copies? Is `<=1.35x` Flash reachable via a fused Triton/CUDA chunk kernel or `C=256`, or is it a T3 FLOP/bandwidth floor?

## Deliverable
Write ONE compact, evidence-backed Markdown report (`<=110` lines, exact `file:line` citations, explicit T1–T4 sieve table, concrete recommendation for `Moissanite-Labs/weft` PR vs optional 1-shot **Head-Split RoPE/NoPE** verification) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike1b_ridge_repair/SOP27_WHY_PEEL_STRIKE1B_RIDGE_REPAIR.md`

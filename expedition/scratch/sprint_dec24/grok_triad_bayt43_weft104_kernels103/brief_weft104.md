# Worker: weft104-arms-engine (Swarm AH — Weft-Loom #104 Matched Arms A-F + 6 Controls, 5 Paired Seeds)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi494_weft104_bayt43_kernels103_128/raw_t0/weft_loom_104_body.md` FIRST! Coordinate on the board with `@bayt43-benchmark` and `@kernels103-cost-profiler` so ALL THREE repos share ONE exact fixture & schema!

## Your Mission (CPU-Scale Matched Learned Models, 5 Paired Seeds, ZERO Gold Leakage!)
1. Build `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_triad_bayt43_weft104_kernels103/weft104_arms/run_weft104_experiment.py` (CPU-only, pure Python + NumPy or CPU PyTorch if fast — NO GPU! Must finish cleanly in <60s for full 5-seed run, plus `--quick` R4 mode <15s, 0 bare `assert`s, R4 3-mode parity!):
   - Implement ALL **6 experimental arms** with **matched parameter budgets** and **5 paired random seeds** (zero gold annotations or test-answer leakage in any deployable arm!):
     - **Arm A1 (Token Transformer Baseline)** & **Arm A2 (Matched Token Recurrent/GRU Baseline)** — operating on raw surface tokens across `ar/en/tr/ja` (+ held-out `sw`).
     - **Arm B (Invariant-Only):** Learned encoder $E(x) \to C$ (trained only on train-world alignments, NOT gold test graphs!); removes all surface tokens & $R$ before reasoning core; decodes answer in requested language.
     - **Arm C (Split Representation):** Reasoning core reads ONLY $C$; residual $R$ retained separately solely for output realization (core cannot read $R$).
     - **Arm D (Adaptive Residual Access):** Reasoning core runs on $C$ and emits a learned uncertainty/gating query to fetch bounded $R$ spans only when ambiguity/quotation/evidentiality demands it!
     - **Arm E (Dual Stream):** Surface token stream + conceptual graph/latent stream exchange gated cross-attention/fusion during inference.
     - **Arm F (Non-Graph Conceptual Latent):** Same cross-language semantic supervision & exact bottleneck bit-budget as Arm B/C, using a continuous compressed latent sequence (NO graph structure!) to separate abstraction benefit from graph structure!
   - Implement ALL **6 Mandatory Controls**:
     1. Matched generic pooling/compression (no semantic alignment),
     2. Learned graph without cross-language alignment,
     3. Single-pivot-language translation (`-> en`),
     4. Retrieval-only baseline with equivalent information,
     5. Shuffled graph (negative control!),
     6. Oracle conceptual graph (strictly labeled **DIAGNOSTIC CEILING ONLY**, never counted as a deployable win!).
2. Evaluate across **all 6 task families** (including adversarial minimal pairs, held-out worlds, held-out composition families, held-out language `sw`, AND exact quotation/wordplay failure controls!) with **mean ± std across 5 paired seeds**!
3. Report negative results brutally honestly: if `Arm B` (invariant-only) loses on quotation/wordplay or evidentiality/scope, quantify EXACTLY what semantic content was erased and test whether `Arm D` (adaptive residual) recovers it at a net compute advantage!
4. Export full per-arm/per-seed/per-length structured results JSON for `@kernels103-cost-profiler` & `@ah-auditor-r4`!

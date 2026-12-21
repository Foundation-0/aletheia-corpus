You are executing SOP-18 Depth-2 Nested Portal Excavation (`Batch E`) on the highest-leverage secondary portals discovered inside our Wave 21 Batch A and Batch D1 reports.

STRICT RULES (K-11 Anti-Skim, Law 4, Law 5, SOP-9/18/19/22b):
- Retrieve FULL primary sources (HTML/PDF text, GitHub repo trees/code/branches/open PRs). Never summarize from titles or abstracts alone.
- ZERO em dashes (`—`) anywhere in your output report. Keep the report <= 55 lines.
- No fabricated claims; explicitly tag anything unverified or rate-limited.

TARGETS (6 Depth-2 Portals):
1. **JoDD (`https://arxiv.org/abs/2612.29437` / `https://arxiv.org/html/2612.29437v1` / PDF):** Low-rank chain CRF (~100K params) with exact $O(LV)$ joint normalization for diffusion LMs. Extract exact CRF energy, transfer-matrix factorization, training objective, inference complexity, and whether it directly solves Wave 1C's factorized-DSSC diversity collapse (`mdlm-owt` D2 `0.723 -> 0.508`) without training from scratch (can a tiny post-hoc CRF head be trained on frozen `Qwen3-0.6B-diffusion` or `open-dcoder-0.5B` logits?).
2. **PACT (`https://arxiv.org/abs/2611.04152` / HTML / PDF):** Draw-then-certify sampled tokens with spacing for parallel diffusion decoding. Extract exact sampling/certification rule, spacing criterion, exact guarantees vs greedy/margin-latching DSSC, and zero-training drop-in feasibility for `open-dcoder-0.5B` and `sumi-7b`.
3. **Denoising Residuals (`https://arxiv.org/abs/2612.11920` / HTML / PDF):** Subtracting masked/decoded progress clocks from carried attention residuals across diffusion steps. Extract exact residual-clock equation, architectural requirements (training-time vs inference-time), and exact connection to Paper 2's radial/tangential RMSNorm geometry + Paper 3's synchronous scan cycle.
4. **`https://github.com/ErstinAn/bd3lms` and `https://github.com/ErstinAn/HDLM` and `https://github.com/ErstinAn/titanprecond`:** Check commits, branches, open PRs, exact code differences from upstream `bd3lms`, whether Erstin An already applied dynamical-seqlen or MACRO to block/hybrid diffusion, and reusable kernels/schedules.
5. **`https://fermionresearch.com/research/one-eighth-the-bits/` and `https://fermionresearch.com/research/neutrino-8b/`:** Extract the exact sub-byte quantization math (codebook/trellis/rotation/bit-packing, bpw, KL/PPL/speed benchmarks vs STQ/NVFP4/PC-WSC) and Neutrino 8B architecture/training details.

REQUIRED OUTPUTS:
1. Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py` on the stripped bare operators of (a) JoDD+PACT+Denoising Residuals and (b) Fermion `one-eighth-the-bits`, saving JSON receipts under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/batch_e_sources/`.
2. Write a crisp, dense, source-cited report (<= 55 lines, ZERO em dashes) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_BATCH_E_DEPTH2_PORTALS.md`
   including: exact equations for all 5 groups, concrete drop-in applicability to our Top-3 HF dLLM targets (`open-dcoder-0.5B`, `DiffusionVL-3B`, `sumi-7b`) and `Moissanite-Labs/quant`, SOP-19 hits + obstructions, and 2 falsifiable Stage-1 experiments with matched nulls and kill gates.
3. Append the new Depth-2 portal entries cleanly to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (without disturbing existing IDs).

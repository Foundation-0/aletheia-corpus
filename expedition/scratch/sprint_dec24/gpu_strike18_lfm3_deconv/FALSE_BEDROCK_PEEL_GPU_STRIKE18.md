# SOP-25 x SOP-27 T1 False-Bedrock Peel: GPU Strike 18 (`LiquidAI/LFM3-1.7B`)

## Trigger
`ASTRA_GPU_STRIKE18_LFM3_REPORT.md` returned `PARTIAL/FRAGILE` with all five GPU arms (`A`, `N_scale`, `S`, `R`, `S+R`) `NA`.

## Four-Test False-Bedrock Sieve
- **T1 (Prototype / Environment / Cache Split — TRIGGERED):** The offline Hugging Face cache for `LiquidAI/LFM3-1.7B` (`f72dfe953f534820b0cbbbff63b003fd2d43ced5`) contained only `config.json` and `README.md` (zero weight shards, zero tokenizer files). Native `Lfm3ForCausalLM` resolution (`13` conv + `6` full-attention + `5` sliding-attention layers, `153` linear projections, `model.embedding_norm.weight` readout) and the entire 5-arm causal factorial pipeline (`9/9` R4 tests in all 3 modes, synthetic CPU 5-arm pass, `15/15 SHA256SUMS`, `apros 0/0`) succeeded completely. Therefore `PARTIAL/FRAGILE` is **100% T1 cache incompleteness**, NOT a scientific refutation of 3-architecture universality or of the 2x2 scale-vs-norm decomposition.
- **T2 (Basis / Metric Swap):** Preserved intact for the real GPU run — all 5 arms (`A`, `N_scale` with untouched `norm_A`, `S` scale-only, `R` norm-only, `S+R` joint) measure forward KL, NLL, PPL, Top-1 agreement, and exact greedy decode parity separately so KL vs PPL effects cannot be confounded.
- **T3 (Dual / Inversion Flip):** Matched null `N_scale` explicitly preserves `norm_A` (fixing the earlier norm confound observed on Gemma-4-E4B-IT) and flips the group-ridge scale delta sign (`2*s_A - s_S`).
- **T4 (True-Bedrock Certificate):** `OPEN_BOUNDARY` (`FALSE_BEDROCK_SUSPECT` cleared as pure T1 environment defect). Immediately dispatching weight-cache download (`hf download LiquidAI/LFM3-1.7B`) followed by full real-GPU execution (`BRIEF_ASTRA_GPU_STRIKE18_LFM3_EXEC.md`), with pre-cached `thinkingmachines/Inkling-2-Mini` as automatic fallback if `LiquidAI/LFM3-1.7B` is gated.

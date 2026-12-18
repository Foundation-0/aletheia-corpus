# Task: Forensic Extraction & G3/G5 Diagnosis on Full 1,244-Tensor Direction-1 Report

**STRICT `H4` COMPLIANCE:** Zero Claude. CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Files Already Generated (DO NOT re-run the 16-minute `tomographic_specializer_engine.py`!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/full_run/TOMOGRAPHY_DISCOVERY_REPORT.json` (2.24 MB, SHA `78b9834ac7a1b589...`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/full_run/AUDIT_RESULT.json` (12 KB)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/deterministic_auditor.py` (639 lines)

## Step 1: Forensic Diagnosis of `G3_RECEIPT_INTEGRITY` and `G5_UNFLOORED_HONESTY` Failures
Inspect `full_run/AUDIT_RESULT.json` completely and trace every single failing item back to `full_run/TOMOGRAPHY_DISCOVERY_REPORT.json` and `deterministic_auditor.py`.
- **Law 2 / Law 3 Strict Rule:** NEVER weaken any auditor gate or hide any real negative finding!
- Classify each failure honestly:
  - Case A (**Genuine edge-case in real weights or auditor parser**, e.g., frozen/untouched vision or unused-token tensors with `delta == 0` causing `NaN` in correlation/cos_sim, OR an expected key name mismatch between real-model scan and synthetic scan): document the EXACT tensor/field names and why it occurred, and if `deterministic_auditor.py` can handle that exact case **fail-closed without weakening ANY gate** (e.g., still catching ALL NaNs in active tensors, still catching ALL negative unfloored deltas, and still passing BOTH `--mutation-test` injected faults!), patch `deterministic_auditor.py` cleanly, re-run `deterministic_auditor.py --report full_run/TOMOGRAPHY_DISCOVERY_REPORT.json --out-dir full_run --mutation-test`, AND re-verify synthetic self-test + 3× R4!
  - Case B (**Real scientific failure in the engine's report**, e.g., `TOMOGRAPHY_DISCOVERY_REPORT.json` actually omitted unfloored raw deltas or actually contains corrupted computations): document EVERY detail honestly; if it's purely a JSON post-processing bug vs a genuine scientific finding, do NOT fabricate data — report it plainly!
  - **CRITICAL CHECK FOR DIRECTION 2:** Verify whether `full_run/INKLING2_SPECIALIZATION_BLUEPRINT.json` is emitted cleanly AND inspect its exact `projection_rank_weights`, `depth_curve_weights`, `certified_laws`, and `mixed_precision_protection_mask`! (If `depth_curve_weights` is empty in `deterministic_auditor.py`, check whether `TOMOGRAPHY_DISCOVERY_REPORT.json` contains real per-layer/per-band depth curve weights from the 24 LLM layers that `G6_BLUEPRINT_SYNTHESIS` should wire into `depth_curve_weights` cleanly!)

## Step 2: Comprehensive Forensic Extraction of ALL 5 Full-Model (1,244-Tensor) Discoveries
Write a Python inspection script (in `full_run/extract_dir1_summary.py`, run with `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`) to extract EXACT verified numbers across ALL 5 scans:
1. **Scan 1 — 3,072 MoE Experts Census (24 layers × 128 experts) + Router Alignment:**
   - NVFP4 (`L0–19`) vs MXFP8 (`L20–23`) per-expert shift stats, Gini coefficient, skewness, top-10% vs bottom-10% concentration ratio (discovery vs validation layers!).
   - Are experts uniformly updated or sharply concentrated? What is the exact router-row $\Delta W_{\text{gate}}$ vs expert-weight $\Delta W_{\text{expert}}$ Spearman $\rho$ and permutation $p$-value?
2. **Scan 2 — 201,024-Token Vocabulary X-Ray (`embed_tokens` + `lm_head`):**
   - Exact top-20 highest-shift tokens AND bottom-20 lowest-shift tokens (with decoded token strings, IDs, `rel_frob`, `cos_sim` — check for thinking tags `<think>`/`</think>`, tool tags, math/code/LaTeX symbols, multilingual/special tokens!).
   - 7-class token bucket statistics + Kruskal-Wallis / Mann-Whitney / Holm-Bonferroni replication from Discovery (even IDs) → Validation (odd IDs)!
   - Compare `embed_tokens` vs `lm_head` shift symmetry/asymmetry!
3. **Scan 3 — Vision Encoder (23 layers) + Multimodal Projector vs LLM Core:**
   - Exact `rel_frob`, `cos_sim`, `PR/min` across early vision layers, late vision layers, `proj_in`/`proj_out`, and LLM core! Did post-training freeze/barely touch vision, shift late vision + projector, or move everything? Verify `vector_1d` tagging!
4. **Scan 4 — Full 24-Layer LLM Core + 144 Loop Controllers (`L6–17`) + `PC-WSC` Resolvent & `P537`:**
   - Exact Discovery (even layers) vs Validation (odd layers) replication for `Q > K > O > V`, `forget > gain > down`, `k > attn/v > mlp`, and router depth bands (`pre_loop` / `looped` / `post_nvfp4` / `tail_mxfp8`).
   - Exact `PC-WSC` resolvent traces $R(\lambda)$ at $\lambda \in \{1, 10, 100\}$, `P537` energy spectrum, and `forget`/`gain` spectral norm deltas!
5. **Scan 5 — `atlas-lean#41883` Hadamard Gaussian Tail Audit (`FWHT B=256`):**
   - Exact Base vs Post excess kurtosis, max-to-RMS ratio, and KS distance to Gaussian after FWHT — did post-training make weights MORE heavy-tailed or MORE Gaussian under Hadamard rotation?

## Required Outputs
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/full_run/REPORT_DIR1_FULL1244.md` (full forensic tables, exact G3/G5 diagnosis, top tokens, blueprint details).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/full_run/FINDINGS_DIR1_FULL1244.md` (**STRICTLY `<= 38` lines**, crisp executive summary with exact verbatim numbers, G1–G6 audit verdict, certified vs rejected laws, blueprint SHA-256, and top surprises!).

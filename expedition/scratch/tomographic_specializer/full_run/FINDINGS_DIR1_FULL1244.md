# FINDINGS — Full 1,244-Tensor Direction-1 Tomographic Specializer (`Inkling-2-Mini-Base` vs `Inkling-2-Mini`)
- **Receipt:** Report SHA `d64bad2d15d9e1d1` (2.36 MB, 806.0s CPU `mmap`, 0 NaNs) | Audit **6/6 PASS** (`G1..G6=True`) | Blueprint SHA `3289bdb974af4d93` (8,314 B).
- **G4 Replication (Held-Out Disjoint Folds):** **27/27 `CERTIFIED_LAW`** (`0` rejected: `[]`).
  1. **`Q > K > O > V` (`CERTIFIED`):** disc `0.5946 > 0.5299 > 0.4389 > 0.4079` | val `0.5880 > 0.5232 > 0.4345 > 0.3960`.
  2. **`forget > gain > down` (`CERTIFIED`):** disc `0.6108 > 0.5516 > 0.4613` | val `0.5943 > 0.5730 > 0.4655`.
  3. **`router_early > late` (`CERTIFIED`):** disc `0.3172 > 0.1992` | val `0.3148 > 0.2030`.
- **Scan 1 — 3,072 MoE Experts (ANTI-CONCENTRATION + 24/24 ROUTER COUPLING!):**
  - NVFP4 `L0–19` (2,560 experts): Gini=`0.0091`, top10/bot10=`1.059`, nibble flip=`0.8300`, FP8 scale rel_L2=`0.8681`, router↔expert ρ=`0.8040` (disc) / `0.8175` (val)!
  - MXFP8 `L20–23` (512 experts, OCP E4M3FN bit-exact): Gini=`0.0696`, top10/bot10=`1.565`, dequant rel_frob=`0.5800`, E8M0 unchanged=`0.2050`, router↔expert ρ=`0.7665` (disc) / `0.8027` (val)!
- **Scan 2 — 201,024-Token Vocabulary X-Ray:** `embed` vs `lm_head` ρ=`0.8827` (p=`0.000999`).
  - `embed` top-6: `[(200051, "'<|unused_200051|>'", 2.0457), (199998, "'<|unused|>'", 1.4209), (200049, "'<|content_invoke_tool_json|", 1.3849), (200006, "'<|content_model_end_samplin", 1.3078), (199999, "'<|endoftext|>'", 1.2465), (200022, "'<|content_tool_error|>'", 1.1288)]`
  - `lm_head` top-6: `[(32, "'A'", 0.811), (6448, "'ãĢĲ'", 0.6426), (200010, "'<|end_message|>'", 0.63), (144134, "'Ð¤Ð¾ÑĤÐ¾'", 0.5901), (68025, "'##'", 0.5827), (865, "'An'", 0.5827)]`
  - `embed` bot-3: `[(200672, "'<id:200672>'", 0.0), (200681, "'<id:200681>'", 0.0), (200680, "'<id:200680>'", 0.0)]`
  - `embed` class mean rel_frob: `{'ASCII English words': 0.3499, 'code/syntax': 0.3972, 'digits': 0.4037, 'math/LaTeX/symbols': 0.412, 'non-ASCII/multilingual': 0.2449, 'special/control': 0.0926}`
- **Scan 3 — Vision Encoder (23L) BITWISE FROZEN vs LLM Core:**
  - Groups: `{'llm_core': 0.59203, 'projector': 0.02559, 'vision_early': 0.0, 'vision_late': 0.0}` (23 vision layers exact `ΔW≡0`; projector `proj_in` cos=`0.99972`, `proj_out` cos=`0.99962`).
- **Scan 5 — Hadamard Gaussian Tail (FWHT B=256):**
  - Attn BF16 (n=24): excess_kurt `-0.00158 -> -0.00535` (`Δ=-0.00377`), max/RMS `1.3744->1.3765`.
  - MXFP8 Experts (n=16): excess_kurt `-0.00249 -> -0.00488` (`Δ=-0.00240`).
- **Blueprint Priors (`projection_rank_weights` & `depth_curve_weights`):** `{"k": 0.2688172856418295, "mlp": 0.5, "o": 0.222629141920563, "q": 0.3016403855230516, "v": 0.20691318691455587}` | depth=`{"early_layers": 0.31716981494439445, "late_layers": 0.19918524115922134, "ratio": 1.5923359235780958}`

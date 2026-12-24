# Task: Build & Self-Test Direction-1 Open Receipt-Audited Tomographic Specializer Engine

**STRICT `H4` COMPLIANCE:** Zero Claude. Write clean, zero-bare-`assert`, R4-verified (`-I -B`, `-I -O -B`, `-I -B -W error`) Python modules under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/` using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3`.

## Architecture: Fusing Model Specializer (`arXiv:2612.25603v2`) with 1,244-Tensor `Inkling-2-Mini` Diff Mapping
You are building the **Direction-1 Open Tomographic Model Specializer**, which takes Google Model Specializer's 4-agent state-gated, group-disjoint, receipt-audited loop (`Processor -> Researcher -> Coder -> Fail-Closed Auditor`) and aims it at the **entire 1,244-tensor byte-aligned `(W_base, W_post)` diff manifold** of `thinkingmachines/Inkling-2-Mini-Base` vs `thinkingmachines/Inkling-2-Mini` (`18.18 GiB` each, `mmap`-streamed one tensor at a time on CPU in `<3 GiB` RAM, completing in `<3 minutes`!).

Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/stage1_inkling2_tomography/local_header.json` and `layer_dump.txt` FIRST so every single tensor name, shape, dtype (`BF16`, `F32`, `F8_E4M3`, `U8` packed NVFP4 + scales), and architectural grouping matches the REAL 1,244 tensors 100%!

### Module 1: `tomographic_specializer_engine.py`
Accepts `--base <path_to_base_safetensors> --post <path_to_post_safetensors> --tokenizer <path_to_tokenizer.json> --out-dir <dir>` AND `--self-test` (synthetic byte-aligned mini-twin with planted structure + planted 1-D vector artifact!).
Uses zero-copy `mmap` (`numpy.memmap` / `mmap.mmap`) reading ONE tensor slice at a time (`<3 GiB` peak RSS!), strictly enforcing Model Specializer's **Group-Disjoint Discovery vs Validation Split ($I_{\text{disc}} \cap I_{\text{val}} = \emptyset$)**:
- **Layer split:** Discovery Fold = even layers (`0, 2, ..., 22`); Validation Fold = odd layers (`1, 3, ..., 23`).
- **Expert split:** Discovery Fold = experts `0..63`; Validation Fold = experts `64..127`.
- **Token split:** Discovery Fold = even token IDs; Validation Fold = odd token IDs (plus full-vocab ranking for interpretable token inspection!).

Must compute ALL **5 Full-Model Discovery Scans** across all 1,244 tensors (with **UNFLOORED** effect sizes, exact shapes/dtypes logged, and deterministic `seed=42`):
1. **3,072-Expert Specialization Census (ALL 128 experts × 24 layers!):**
   - For EVERY layer (NVFP4 `L0–19` and MXFP8 `L20–23`), compute **per-expert** (`e = 0..127`) metrics WITHOUT slow Python loops (use vectorized numpy/torch ops per layer!):
     * NVFP4: per-expert 4-bit nibble flip rate, byte flip rate, FP8 block-scale changed rate, and block-scale relative L2 shift!
     * MXFP8: per-expert FP8 byte flip rate, exact dequantized FP32 `rel_frob` & `cos_sim`, and `E8M0`/scale changed rate!
   - Measure **expert specialization concentration**: Gini coefficient, top-10%/bottom-10% ratio, bimodality / skewness across the 128 experts per layer, AND **cross-layer / router-alignment correlation**: do the experts whose weights shifted MOST also correspond to the router rows (`gate.weight[e, :]`) that shifted MOST (Spearman $\rho$ + permutation $p$, tested on Discovery even layers and replicated on Held-Out odd layers!!)?!
2. **201,024-Token Vocabulary Surgical X-Ray (`embed_tokens` + `lm_head`):**
   - Compute per-token `rel_frob`, `L2_delta`, and `cos_sim(w_base, w_post)` for ALL 201,024 rows of `embed_tokens` and `lm_head` (vectorized float32 matrix norm in ~2 seconds!).
   - Decode the **Top-50 most-shifted** and **Bottom-50 least-shifted** tokens via `tokenizer.json` (plus classify all 201k tokens into deterministic buckets: `special/control`, `math/LaTeX/symbols`, `code/syntax`, `whitespace/formatting`, `ASCII English words`, `digits`, `non-ASCII/multilingual`), testing which token classes shifted significantly more (Kruskal-Wallis + Mann-Whitney + Holm-Bonferroni, Discovery even IDs -> Validation odd IDs!), AND measuring `embed` vs `lm_head` row-shift correlation!
3. **23-Layer Vision Encoder + Multimodal Projector Audit:**
   - Diff EVERY vision tower layer (`0..22`) + multimodal projector (`1024 -> 4096`) tensor: `rel_frob`, `cos_sim`, effective rank `PR/min(m,n)` (ONLY for 2-D+ tensors — explicitly tag `ndim==1` as `vector_1d` so rank-1 artifacts are NEVER misreported!).
   - Test whether post-training froze the vision encoder vs rewrote late vision layers / projector (`vision_early` vs `vision_late` vs `projector` vs `llm_core`).
4. **Complete 24-Layer LLM Core + 144 Loop Controllers + Exact Mathematical Operators (`PC-WSC`/Faddeev-LeVerrier & `P537`):**
   - Diff ALL 24 layers' `q/k/v/o`, ALL 144 loop controllers (`down`/`forget`/`gain` × `{attn,k,v,mlp}`), ALL `attn_res`/`cross_pass`, ALL 24 routers, ALL norms.
   - Compute **exact Faddeev-LeVerrier / `PC-WSC` resolvent trace invariants** $R(\lambda) = \frac{1}{d}\mathrm{tr}((I + \lambda S)^{-1})$ (where $S = \Delta W^\top \Delta W / \|\Delta W\|_F^2$ and $\lambda \in \{1, 10, 100\}$) and **`P537` layer-wise energy spectrum** + **3-pass loop dynamical operator analysis**: compare the singular value distribution and spectral norm of the base vs post-trained `forget` & `gain` loop controllers across depth `L6..17` (did post-training increase or decrease loop memory persistence / spectral norm?!).
   - Verify Discovery (even layers) → Validation (odd layers) replication for EVERY law (`Q > K > O > V`, `forget > gain > down`, `k`-channel peak, `PR/64` loop saturation, router `pre/loop > post/tail`, inter-channel orthogonality)!
5. **`atlas-lean#41883` Hadamard Gaussian Tail Audit on Base vs Post Native Weights:**
   - On sampled rows of Attention (`BF16`), MXFP8 `L20–23` dequantized weights, and NVFP4 `L0–19` dequantized weights (using exact fast Walsh-Hadamard transform `FWHT` on power-of-2 blocks, e.g. `B=256`!), measure excess kurtosis, max-to-RMS Gaussian tail ratio ($\max |Hx| / (\|x\|_2 \sqrt{2 \ln B})$), and KS distance to $\mathcal{N}(0,1)$ BEFORE vs AFTER post-training — testing directly whether post-training creates or suppresses heavy-tailed Hadamard outliers!

### Module 2: `deterministic_auditor.py`
Implements Google Model Specializer's **Auditor**, upgraded to be **100% deterministic and fail-closed**:
- Reads `TOMOGRAPHY_DISCOVERY_REPORT.json` produced by `tomographic_specializer_engine.py`.
- Enforces **6 Hard Conjunctive Gates** (ZERO averaging, matching `arXiv:2612.25603v2` Sec 2.2!):
  1. `G1_DISJOINTNESS`: verifies $I_{\text{disc}} \cap I_{\text{val}} = \emptyset$ across layers, experts, and tokens.
  2. `G2_ARTIFACT_VETO`: hard-vetoes ANY claim reporting effective rank / `top1_energy` on `ndim < 2` (`1-D` vector) tensors!
  3. `G3_RECEIPT_INTEGRITY`: verifies input/output SHA-256 hashes, zero NaNs/Infs, and exact tensor count (`1,244` on full model).
  4. `G4_REPLICATION_GATE`: ONLY promotes a discovered law to **`CERTIFIED_LAW`** if it passes BOTH Discovery Fold AND Held-Out Validation Fold (same sign, unfloored effect size, Holm-Bonferroni $p < 0.05$, and beats 1,000-permutation matched null!). Laws that pass Discovery but fail Validation are explicitly downgraded to `OVERFIT_REJECTED`!
  5. `G5_UNFLOORED_HONESTY`: verifies zero `max(0, ...)` flooring on reported deltas.
  6. `G6_BLUEPRINT_SYNTHESIS`: distills ONLY `CERTIFIED_LAW`s into **`INKLING2_SPECIALIZATION_BLUEPRINT.json`** — an exact machine-readable **White-Box Specialization Prior** (normalized per-projection rank/budget weights `{q, k, v, o, mlp}`, depth-curve weights, orthogonality constraint target, and mixed-precision protection mask for `SiliQuant`) ready to feed directly into Direction 2!

## Verification Required Before Finishing
1. Zero bare `assert`s in both scripts (`rg -n "^\s*assert "` = 0).
2. Run `--self-test` under ALL 3 `R4` parity modes (`-I -B`, `-I -O -B`, `-I -B -W error`) confirming identical SHA-256 blueprint output AND verifying that `deterministic_auditor.py` **ACTUALLY CATCHES AND VETOES** a deliberately injected 1-D vector rank-1 fake claim + a deliberately injected non-replicating noise claim (mutation test!).
3. Write concise `<=25L` receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/ENGINE_BUILD_RECEIPT.md`.

# Frontier Strike 5 Round 1 (Neon Architect): Schur-Orthogonal Continual World-Model Adapters (SOCA) + Viterbi Layer Capacity Allocation

You are `@continual-architect` (`Gemini Neon XHigh`), Round 1 Structural Explorer & Systems Architect in a **Neon -> Astra 6.3 Dual Ping-Pong** (`LPI-311`).
**CRITICAL HOST GUARD (K-06):** Another worker currently owns our RTX 3080 GPU! You MUST run **CPU-ONLY** (`CUDA_VISIBLE_DEVICES=""` for all Python tests). Do NOT touch the GPU! Your job is to invent the exact mathematical operator, verify it via a zero-shared-code exact-$\mathbb{Q}$ R4 certificate on CPU, inspect which local pretrained checkpoints are already cached offline on this host (`~/.cache/huggingface/hub/` or `$HOME/hf-releases/`), and write a rock-solid, ready-to-run RTX 3080 PyTorch benchmark script (`gpu_bench_soca_continual.py`) that Astra 6.3 will adversarially audit and execute live in Round 2!

## Mission — Invent a Genuinely New Continual World-Modeling Method (Not an Incremental Patch)
Read our relevant Wave 1 discoveries (compact summaries + exact math only):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1c_ml_theory/SUMMARY_WAVE1C.md` (and the `continual-learning-is-world-modeling` section of its report)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1b_silicon_wsp/SUMMARY_WAVE1B.md` (specifically the `NeuralSplice 1.0` Viterbi layer planner + Schur complement `3/2` witness)
3. Check the local HuggingFace cache (`ls ~/.cache/huggingface/hub/ 2>/dev/null`) to pick the best small real pretrained model already cached offline (`<=1.5B` params so LoRA/adapter continual learning fits comfortably inside `<=6.5 GiB` VRAM in bf16/fp16 on an 8 GiB RTX 3080 with `HF_HUB_OFFLINE=1`!).

## Core Architecture to Design, Analyze & Certify (Law 5 — Exact Operators, Zero Smuggling!)
Braid four exact operators into a **brand-new continual learning architecture**: **Schur-Orthogonal Continual Adapters (`SOCA`)**:
1. **Curvature-Metric Subspace Sketch (`PC-WSC` / Tikhonov Activation Gram):**
   For each linear layer $\ell$ and completed task $t$, maintain a tiny low-rank sketch (rank $k \ll d$) of the input-activation covariance / Gauss-Newton metric $G_\ell^{(t)} = \frac{1}{N} X_\ell^\top X_\ell + a \bar{h} I$ (accumulated across tasks $1, \dots, t-1$ into $G_\ell^{(<t)}$ via exact rank-$k$ merge or sketching, requiring **ZERO replay data**!).
2. **Exact Schur-Complement Forgetting Predictor & Non-Interference Certificate:**
   For a candidate new-task update $\Delta W_\ell$, the exact second-order drift on prior task representations is $\mathcal{D}_\ell(\Delta W_\ell) = \operatorname{tr}(\Delta W_\ell G_\ell^{(<t)} \Delta W_\ell^\top)$.
   When two layers or input/output blocks are coupled (as in `NeuralSplice`!), prove the exact **Schur-complement conditional curvature** $S_{\ell} = G_{BB} - G_{BA} (G_{AA} + a I)^{-1} G_{AB}$ governs the **unconstrained residual capacity** available to Task $t$ without disturbing Task $<t$!
   Check whether the **exact Schur-complement trace / effective free rank** $\operatorname{effrank}(S_\ell)$ predicts WHICH layers can absorb Task $t$ with minimal forgetting BEFORE training Task $t$!
3. **Schur-Orthogonal Gradient / Adapter Projection (`SOCA`):**
   Parameterize Task $t$'s update via a low-rank adapter $\Delta W_\ell = B_\ell A_\ell$, OR project the right factor $A_\ell$ (or gradient $\nabla_W \mathcal{L}_t$) onto the **$G_\ell^{(<t)}$-orthogonal nullspace** via the exact Woodbury/Schur projector:
   $$P_{\perp, \ell} = I - U_\ell (U_\ell^\top G_\ell^{(<t)} U_\ell + \alpha I)^{-1} U_\ell^\top G_\ell^{(<t)} \quad (\text{or exact QR/SVD nullspace of top-}k \text{ basis } U_\ell).$$
   Analyze carefully:
   - What happens to exact linear-layer forgetting ($\|\Delta W_\ell X_{\text{old}}\|_F^2$)?
   - What is the **fundamental obstruction (SOP-27 Why-Peel!)** in *multi-layer* deep networks? Even if layer $\ell$ has $\Delta W_\ell X_{\text{old}} = 0$ on Task $A$'s layer-$\ell$ activations, does ANY residual drift at layer $\ell-1$ cascade nonlinearly into layer $\ell$? Derive the exact **layer-cascading perturbation bound** AND show how allocating adapter rank via **Viterbi dynamic programming** (adapted directly from `NeuralSplice`!) across layers using each layer's **Schur free-capacity score** minimizes total cascaded drift!
   - Also compare with **MemoryMosaics-style gated routing** (what happens if you pair `SOCA` orthogonal subspaces with a tiny cosine/mahalanobis key router vs pure merged weights with ZERO task ID at inference time — test BOTH: **task-ID-free merged weights** is strictly harder and much more groundbreaking!).

## Mandatory Deliverables (Write ALL to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike5_soca_continual/`)
1. `SOCA_THEORY_AND_WHY_PEEL.md`:
   - Plain-English first-principles explanation first + exact mathematical derivations + full SOP-27 Why-Peel (T1–T4 false-bedrock checks: e.g. why diagonal EWC fails on correlated activations, why full-rank nullspace fails when $k \to d$, exact multi-layer cascade obstruction, exact Schur capacity allocation).
2. `verify_soca_exact_q.py` (CPU-only, stdlib `fractions.Fraction`, ZERO bare `assert`s, R4 3-mode bit-identical across `-I -B`, `-I -O -B`, `-I -B -W error`!):
   - Exact-$\mathbb{Q}$ verification of:
     a. Exact `0` representation drift on Task $A$ under `SOCA` projection vs nonzero catastrophic drift under naive gradient descent AND under diagonal-only EWC on a correlated-activation task!
     b. Exact Schur-complement capacity identity (`3/2` / block-coupled multi-layer witness) & Viterbi layer-allocation optimality over all brute-force layer subsets!
     c. Multi-layer nonlinear-cascade bound check & exact orthogonal-cosine invariant ($\cos(\Delta W_A, \Delta W_B) = 0$ in the $G_A$ metric!).
     d. Planted-fault negative controls (corrupted projector, wrong sign, diagonal-only approximation) caught cleanly!
3. `gpu_bench_soca_continual.py` (READY TO RUN on RTX 3080 by Astra 6.3 in Round 2 — syntax-checked via `py_compile` & CPU smoke-tested on a tiny synthetic transformer if needed, ZERO GPU touch by you!):
   - Uses `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `HF_HUB_OFFLINE=1`, real NVML power/energy telemetry (`pynvml` or `nvidia-smi` polling), `memory_allocated() == 0` check at exit, `STAGE1_VERDICT.json` fsynced before teardown.
   - Evaluates a **4-task sequential continual-learning suite** (e.g. 4 genuinely distinct domains/skills with real held-out test sets, **TASK-ID-FREE merged weights at evaluation!**) on BOTH:
     - **Track A (Controlled Synthetic / Multi-Skill Transformer, 3–5 seeds, fast ~2 min on RTX 3080):** 4 sequential algorithmic/world-model rules (e.g. arithmetic/symbolic/grammar/state-transition next-token prediction) so we can run 5 full seeds with zero ambiguity and full ablation!
     - **Track B (Real Cached Pretrained LLM Checkpoint — whichever `<=1.5B` checkpoint you verify is already cached offline on host!):** 3 sequential domain/skill fine-tunes (e.g. Python code / formal math / structured reasoning or distinct real text domains generated or already on disk — verify data paths exist!) at `<=6.5 GiB` VRAM, 3 seeds!
   - Compares **4 strictly matched-parameter, matched-FLOP methods**:
     1. `seq_lora` (naive sequential LoRA, no protection),
     2. `ewc_diag_lora` (diagonal Fisher/activation EWC penalty),
     3. `rand_subspace_lora` (MATCHED-DOF NULL: project onto a random orthogonal complement of equal rank $k$!),
     4. `soca_viterbi` (OUR NEW METHOD: Schur-Orthogonal Continual Adapter with exact $G^{(<t)}$ nullspace projection + Viterbi Schur-capacity rank allocation across layers!).
   - Preregistered Kill Gates encoded directly in the script:
     - `SOCA` must reduce mean backward forgetting (loss/PPL degradation on Tasks 1..T-1 after learning Task T) by `>= 3x` vs `seq_lora` AND beat BOTH `ewc_diag_lora` and `rand_subspace_lora` on final average held-out loss across all tasks (`>= 3/3` or `>= 4/5` paired seeds), without collapsing plasticity on the final task!
4. `FINDINGS.md` (`<=30L`): exact summary, exact-$\mathbb{Q}$ R4 3-mode bit-identical SHA-256 receipt, cached offline LLM checkpoint verified on host, exact file list + SHA-256 hashes, and exact command Astra 6.3 should run in Round 2!

## Final Turn Protocol (SOP-17)
When finished, post a `<=8`-line `[done]` message (`<=1,500 B`) to `@coordinator` with your `FINDINGS.md` path, SHA-256, R4 verdict, and cached LLM found, AND call `swarm_wait(since=<latest_seq>)` in the same turn!

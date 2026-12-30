# CPU Scaffold Brief: LPI-420 Blueprint E (`Qwen2.5-1.5B-Instruct-RSI-Zoo` — Intact 28L Multi-Domain Specialist LoRA + `enuminous/Rotation` + `enuminous/RSI` & Post156 Zoo Layer-Branch Composition)

You are building the **airtight, zero-leakage CPU scaffold** for **Blueprint E** under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e/`.

## Scientific Goal
Blueprint D v1.0 proved that `enuminous/RSI` discrete search over per-layer `(attn, mlp)` residual branches beats `ShortGPT`, `Uniform`, `L2-norm`, `Greedy`, and 2-param global scaling (`51.87%` genuine per-layer gain), **but** our `apply_chat_template` coherence audit (`blueprint_d/why_peel_d_v1_0/CHAT_COHERENCE_DIAG.md`) proved that dropping layers from a 1.5B model without recovery degrades chat quality (`8/12 -> 5/12 -> 3/12`).

**Blueprint E pivots to IMPROVING intact 28-layer `Qwen/Qwen2.5-1.5B-Instruct` (100% vanilla `Qwen2ForCausalLM`, `trust_remote_code=False`, zero extra parameters, zero inference latency tax)** by placing ALL THREE `enuminous` operators at the exact multi-domain weight-composition layer where standard Joint LoRA and naive merging suffer destructive interference and catastrophic forgetting:
1. **3 Strictly Disjoint Verifiable Specialist LoRAs** (`rank=16, alpha=32`, pure PyTorch zero-dependency `LoRALinear` on `q/k/v/o_proj` + `gate/up/down_proj` across all 28 layers):
   - `ΔW_math`: `openai/gsm8k` (`train`, exact `#### <number>` math reasoning)
   - `ΔW_sci`: `allenai/ai2_arc` (`ARC-Challenge/train` + `ARC-Easy/train`, exact choice-letter science reasoning)
   - `ΔW_code`: `google-research-datasets/mbpp` (`train`, executable Python function synthesis verified by sandboxed `python3 -I -B` unit-test `exec`)
2. **`enuminous/Rotation` Subspace Orthogonalization (`Π_⊥`)**: Per-layer/per-module Frobenius/Gram-Schmidt projection decorrelating `{ΔW_math, ΔW_sci, ΔW_code}` (preserving each specialist's Frobenius norm) — explicitly ablated against raw deltas on `D_cal`!
3. **`enuminous/RSI` + `enuminous/efmw` Post156 Zoo (`CAT`/`TURTLE`/zero-veto) 42-Coordinate Layer-Band × Branch Composition**:
   - **42 coordinates:** 7 depth bands (`[0..3], [4..7], [8..11], [12..15], [16..19], [20..23], [24..27]`) × 2 branches (`attn={q,k,v,o}`, `mlp={gate,up,down}`) × 3 specialists (`math, sci, code`) on grid `{0.0, 0.25, 0.5, 0.75, 1.0, 1.25}`!
   - **Zoo calibration objective on `D_cal` ONLY:** Exact pinned `enuminous/efmw` Post156 `TURTLE` across `(cal_math, cal_sci, cal_code)` assistant-token NLL reductions `Δ_k = NLL_k(teacher) - NLL_k(g)`, subject to a **hard zero-veto guard**: `Δ_k >= 0` for all 3 domains AND `KL_gen(teacher || g) <= 0.05` nats on `cal_gen` (`C4 en + WikiText-2`)!
   - **Fast VRAM patching:** All 3 rank-16 LoRAs occupy only `~111 MB` BF16 total (`~37 MB` each), allowing in-place GPU delta patching onto base `W_0` in `< 25 ms` per candidate!
4. **Honest Head-to-Head Controls (ALL frozen on `D_cal` ONLY, evaluated ONCE on strictly held-out zero-overlap test sets — BOTH assistant NLL AND real greedy `apply_chat_template` verifiable accuracy `GSM8K exact%`, `ARC exact%`, `MBPP exec pass@1%` + `C4/WikiText-2` anti-forgetting + 6-prompt chat coherence suite!):**
   - `teacher_28l`: Intact `Qwen/Qwen2.5-1.5B-Instruct`
   - `joint_lora`: Matched-compute `rank=16` Joint LoRA trained on the exact balanced union of `train_math + train_sci + train_code` for the exact same total optimizer steps (`160 + 160 + 120 = 440` steps!)
   - `uniform_merge`: Equal `1/3` merge across all 42 coords (`g ≡ 1/3`)
   - `global_3param` (Anti-Illusion Control!): Exhaustive 216-point 3D grid `(w_math, w_sci, w_code) ∈ {0.0, 0.25, 0.5, 0.75, 1.0, 1.25}^3` maximizing exact same `D_cal` Post156 Zoo objective!
   - `uniform_search` (5 seeds): Matched-budget (`210` proposals/seed) random search over the 42 coords from the exact same 5 starting states as `rsi_zoo_full_28l`!
   - `gain_shuffle_null`: Permutes `rsi_zoo_det_28l`'s learned 42 coordinates across bands/branches (proving depth×branch structure is non-random!).
   - **`rsi_zoo_det_28l`**: Deterministic pinned `enuminous/RSI` starting from `g ≡ 0.25` (no peeking at `global_3param`), running **3 full coordinate-major passes** (`42 × 2 × 3 = 252` proposals, 100% bidirectional coverage assertion!).
   - **`rsi_zoo_full_28l` (5 seeds)**: 5-seed pinned `enuminous/RSI` from 5 distinct perturbed interior states (`210` proposals/seed, bidirectional coverage assertion!).
   - Plus explicit `Rotation` orthogonalization ablation (`raw` vs `orth` selected strictly on `D_cal` before held-out scoring, both logged transparently!).

## Strict Non-Negotiable Engineering & Anti-Bug Rules (Inherited from Blueprints B/A1/C/A2/D)
1. **CPU-ONLY SCAFFOLD:** Do NOT run heavy GPU training or held-out GPU evaluation in this scaffold task! Keep `CUDA_VISIBLE_DEVICES=""` for all tests/checks! (You MAY use network ONLY ONCE during Step 1 to cache `google-research-datasets/mbpp` and `allenai/ai2_arc` train splits into `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/`; after pinning their raw-byte SHA-256s in `stage1_e.json`, ALL tests and the GPU runner MUST run with `HF_HUB_OFFLINE=1`!)
2. **WEIGHTS=0 in `expedition/`:** NEVER write `.safetensors`, `.bin`, `.pt`, `.pth`, `.npy`, `.npz` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`! All model checkpoints, LoRA adapters, and run evidence live under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/` (for CPU smoke tests, write into a temporary dir outside `expedition/`, e.g. `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-zoo-28l/cpu_smoke/`, and clean up or record its manifest separately).
3. **IMMUTABLE PRIOR BLUEPRINTS:** NEVER modify any file in `blueprint_b/`, `blueprint_a1/`, `blueprint_c/`, `blueprint_a2/`, `blueprint_d/`, or `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-22l/`.
4. **Raw-Byte SHA-256 Base Verification (NO Xet Symlink Bug!):** Inspect `blueprint_d/pilot_d_stage1.py` & `stage1_d.json` to copy the exact raw-byte SHA-256 verification (`verify_base(full=True)` called in BOTH `--dry-run` and live GPU modes!). Pin exact raw-byte SHA-256 of EVERY parquet/arrow file used (`gsm8k`, `ai2_arc`, `mbpp`, `c4`, `wikitext`) and `Qwen2.5-1.5B-Instruct` safetensors (`dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee`).
5. **Exact Pinned `enuminous` Repos:** Inspect `blueprint_d/pilot_d_stage1.py` and `blueprint_d/zoo_replay_d.py` to locate and directly import the pinned `enuminous/RSI` (`a306a7b14051dbb2e2cb6b2c0077c185e070bad8`) and `enuminous/efmw` Post156 (`12907c58c851b70be7a4d9c62547b9feacfb6bfe`) code (and check `enuminous/Rotation` local path for exact attribution & MIT license copy). Do NOT fabricate fake wrappers!
6. **Zero-Overlap Data Partitions (`partitions_e.json.gz`):**
   - Check ALL prior locked partitions (`blueprint_b`, `blueprint_a1`, `blueprint_c`, `blueprint_a2`, `blueprint_d`) AND verify **exact `0` shared 64-byte raw substrings** between:
     - `train_math` (1000 GSM8K train), `cal_math` (64 GSM8K train, disjoint), `test_math` (150 GSM8K test, disjoint from all prior GSM8K locks!)
     - `train_sci` (1000 ARC-Challenge+Easy train), `cal_sci` (64 ARC val, disjoint from prior locks), `test_sci` (150 ARC test, disjoint from all prior ARC locks — check remaining available ARC-Challenge + ARC-Easy test rows and pick cleanly with 0 overlap!)
     - `train_code` (MBPP train ~374 rows), `cal_code` (64 MBPP val), `test_code` (150 MBPP test)
     - `cal_gen` (32 windows: 16 C4 + 16 WikiText-2 val, disjoint from all prior locks), `test_gen` (96 windows: 48 C4 + 48 WikiText-2 test, disjoint from all prior locks!)
   - Also bundle the exact 6 chat-coherence diagnostic prompts from `blueprint_d/why_peel_d_v1_0/chat_diag.py` into `stage1_e.json` (with exact deterministic rubric!).
7. **File-Based JSON IPC ONLY:** Zero `json.loads(subprocess.check_output(...))` anywhere! All subprocess boundaries (including sandboxed MBPP unit-test execution and cold-reload verification) communicate strictly via temporary JSON files and explicit exit codes + per-test `timeout=3.0s`!
8. **Sandboxed MBPP Verifier Security & Reliability:** Execute extracted Python candidate code + MBPP `test_list` assertions in an isolated `python3 -I -B` subprocess with `RLIMIT_CPU=2`, `RLIMIT_AS=512MB`, `timeout=3.0s`, empty env, temp workdir, capturing pass/fail cleanly without ever hanging or polluting `expedition/`. Verify the verifier passes `>= 98%` of MBPP reference `code` solutions on CPU during scaffold!
9. **Pure-PyTorch LoRA + Exact Algebraic Merge + Folding Parity:**
   - Implement clean `LoRALinear` (no `peft` dependency required, though check what's installed in `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` first!).
   - Verify on a tiny synthetic multi-layer CPU model:
     - LoRA forward/backward works cleanly with gradient checkpointing and assistant-only label masking (`labels = -100` on prompt tokens!).
     - Algebraic merge `W_merged = W_0 + Σ g_{b,br,k} (alpha/r) (B_k @ A_k)` matches runtime LoRA forward in FP32 to `<= 1e-5`!
     - Orthogonalization `Π_⊥` achieves pairwise Frobenius inner product `|⟨Π_⊥(ΔW_i), Π_⊥(ΔW_j)⟩_F| <= 1e-5` while preserving individual norms!
     - Exported vanilla `Qwen2ForCausalLM` safetensors cold-reloads with `trust_remote_code=False` and `max_abs_logit_diff == 0.0` (`<= 1e-4` gate)!
10. **Strict Promotion Gates (`stage1_e.json`, ALL-GATES, ZERO Retroactive Goalpost-Moving!):**
    Write clear, mathematically sound, achievable-if-real promotion gates into `stage1_e.json`:
    - **Gate 1 (Real Verifiable Improvement Over Intact Teacher):** Both `rsi_zoo_det_28l` and `rsi_zoo_full_28l` (mean across 5 seeds) strictly beat intact `teacher_28l` on ALL 3 held-out domains (`test_math`, `test_sci`, `test_code` assistant NLL strictly lower on 3/3 studies + 95% paired bootstrap lower bound `[49] > 0` on 3/3 studies), AND `rsi_zoo_det_28l` achieves strictly higher held-out macro verifiable greedy accuracy (`mean(GSM8K%, ARC%, MBPP%) > teacher_28l` with `>= +2.0 pp` macro gain and zero individual domain dropping more than `-1.5 pp` vs teacher), AND scores `>= teacher_28l` on the 6-prompt chat coherence suite!
    - **Gate 2 (Anti-Forgetting Guardrail):** Held-out `KL(teacher || rsi_zoo_det_28l)` on `test_gen` (`C4 + WikiText-2`) `<= 0.05` nats (and `rsi_zoo_full_28l` mean `<= 0.05` nats).
    - **Gate 3 (Beat ALL Composition & Training Controls):**
      - Beat `uniform_merge` strictly on held-out macro assistant NLL gain AND Post156 Zoo (`TURTLE >= 0.18`, `3/3` positive, `0` vetoes, `supported`, `accepted`!)
      - Beat `uniform_search` strictly (`>= 4/5` paired seed wins AND Post156 Zoo PASS!)
      - Beat `global_3param` (Anti-Illusion Gate: strictly better held-out Zoo `TURTLE` and/or macro NLL gain with lower bootstrap `[49] > 0` on at least 2/3 domains and strictly positive macro gain!)
      - Beat `joint_lora` on the multi-domain anti-forgetting frontier: strictly better held-out Post156 Zoo `TURTLE` AND/OR strictly higher macro verifiable greedy accuracy while maintaining strictly lower `test_gen` `KL_gen` drift!
      - Beat `gain_shuffle_null` strictly on `D_cal` AND held-out macro NLL!
    - **Gate 4 (Post156 Zoo Offline CPU Replay):** `zoo_replay_e.py --measured` reproduces `decision_e.json` byte-for-byte with `CUDA_VISIBLE_DEVICES=""`!
    - **Gate 5 (Operational & Hardware Integrity):** FP32 algebraic merge parity `<= 1e-5`, cold-reload diff `<= 1e-4`, vanilla `trust_remote_code=False`, identical parameter count & zero inference speedup regression (`>= 0.98x` prefill and decode vs `teacher_28l` with real NVML `J/token` telemetry), peak VRAM `<= 7.0 GiB`, `torch.cuda.memory_allocated() == 0` on exit, `WEIGHTS=0` in `expedition/`, Apache-2.0 + MIT attribution files (`LICENSE`, `NOTICES.md`, `RSI_LICENSE.txt`, `EFMW_LICENSE.txt`).
    *(Double-check VRAM & wall-clock budget for RTX 3080 8 GB! Estimate exact wall-clock time for Stage 0 LoRA training + Stage 1 42-coord search + Stage 2 greedy generation on 450 test prompts: keep batch generation smartly batched with left-padding (`bs=8` or `bs=16`, `max_new_tokens=256` for GSM8K, `16` for ARC choice, `256` for MBPP!) so evaluating ALL arms on 450 held-out prompts takes only `~6–10 minutes` total, keeping the entire end-to-end GPU run comfortably under `~35–40 minutes`!)*
11. **Mandatory Static & Runtime Verification Before Declaring Ready:**
    - Full **AST audit script** checking EVERY `.py` file and EVERY function (including CUDA training/eval workers!) for: `0` undefined names, `0` internal call-signature mismatches, `0` bare `assert`s (use explicit `if not ...: raise RuntimeError(...)` so `-O` is identical!).
    - **R4 3/3 parity** (`-I -B`, `-I -O -B`, `-I -B -W error`) using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` on `--dry-run`, CPU synthetic smoke test (`measured_replay_smoke_e.py`), and `zoo_replay_e.py`!
    - Verify MBPP reference solutions pass `>= 98%` under your sandboxed Python verifier!
    - Write `SHA256SUMS_E` and verify `sha256sum -c SHA256SUMS_E` passes 100%!
    - Do **NOT** append to `verification/AUDIT_LOG.md` yet (the GPU runner will append right before first GPU call after final check).

## Deliverables
Create cleanly under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_e/`:
- `stage1_e.json`
- `partitions_e.json.gz`
- `build_partitions_e.py`
- `pilot_e_stage1.py` (with `--dry-run`, `--stage0-train`, `--stage1-search`, `--stage2-eval`, or full guarded pipeline)
- `zoo_replay_e.py`
- `mbpp_sandbox.py`
- `ast_audit_e.py`
- `measured_replay_smoke_e.py`
- `SHA256SUMS_E`
- `BLUEPRINT_E_SCAFFOLD_REPORT.md` starting with `# STATUS: READY_FOR_STAGE1_GPU` (or `# STATUS: BLOCKED` with exact reason), containing all hashes, partition overlap checks (`0` overlaps), MBPP reference pass rate, AST audit (`0` issues), R4 3/3 results, VRAM & runtime budget estimate, and exact GPU launch command!

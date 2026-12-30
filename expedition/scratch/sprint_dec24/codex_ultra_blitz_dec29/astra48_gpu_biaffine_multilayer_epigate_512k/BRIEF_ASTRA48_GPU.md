# ASTRA-48-GPU: Frozen Pretrained Backbones + Deep-Layer Biaffine Graph Extractor & Multi-Layer Epistemic Gate Through 512K Tokens

## Context & Causal Objective (SOP-25 Surgical Inversion of ASTRA-47-GPU)

Read `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra47_gpu_pretrained_graph_epigate_256k/ASTRA47_GPU_REPORT.md` first (you may reuse its strictly quarantined split generator `design47.py` and CUDA ledger `ledger47.cu` conventions, while upgrading the two diagnosed bottlenecks cleanly).

`ASTRA-47-GPU` established three landmark facts on our RTX 3080 Laptop GPU (8 GiB VRAM, `100%` frozen pretrained weights, zero backbone finetuning):
1. Swapping ONLY the epistemic gate to frozen `SmolLM2-360M` rescued the historical 256K benchmark from `161/576 (27.95%)` to `533/576 (92.53%)` (`0/4,520` historical decoys committed; `0.9700` OOD AUROC; `0.9999` matched-octet AUROC; `Qwen2.5-0.5B` replicated `0.9427` OOD AUROC, `357/576` exact 8-way octets, `0.8164` retraction F1).
2. Full attention on `SmolLM2-360M` OOMs at `112,237` tokens on RTX 3080, whereas our `O(1)`-VRAM graph co-processor ran flat at `824.73 MiB` through `256K` tokens (`12,293 tok/s`, `<0.36%` time overhead vs `LOCAL`).
3. **Two exact, surgical bottlenecks blocked full end-to-end victory:**
   - **Bottleneck A (Pointer Extraction = 215/216 first-miss failures!):** The Block-8 64-dim 5-word local tagger missed `1,966/4,608` clean facts (`20.83%` learned E2E at `256K`) and got `0/72` operands on `"ended"` retractions (even when the gate correctly predicted `RETRACT` on `67/72`!), because early Block 8 + a 5-word local window cannot resolve passive voice (`"X was chosen as R by Y"`), fronted clauses (`"For Y, X now serves as R"`), or nominalized retractions (`"For Y, the service of X as R ended"`).
   - **Bottleneck B (Epistemic Decision Calibration & Double-Negative/Counterfactual Generalization):** On `SmolLM2-360M`, `0/72` double-negative positive contrasts (`"It is false that X lacks..."`) passed, `47/72` fantasy counterfactuals leaked (`12.31%` conditional OOD FPR), and `43/72` `"formerly"`/`"longer"` retractions became `NON_ASSERT` (`0.7580` retraction F1).

**Mission of ASTRA-48-GPU:** Test whether keeping **100% frozen pretrained backbones** (`HF_HUB_OFFLINE=1`, BF16, zero backbone gradients) while upgrading to:
1. **Deep-Layer Biaffine Span-Pair Extractor (`BIAFFINE-PTR`)** reading contextualized token spans from upper-middle frozen layers (scoring `(src_span, dst_span, rel)` jointly over full-clause span pairs + `NULL` class, zero test templates/vocab/rules), and
2. **Multi-Layer Epistemic Gate (`ML-EPIGATE`)** combining multiple frozen layers (learned layer-mix + terminal & attention pooling + validation-locked margin/temperature calibration) across a **controlled local frozen-backbone scaling & instruction ladder**:
   - `HuggingFaceTB/SmolLM2-360M` (724 MB — exact ASTRA-47 baseline comparison!)
   - `Qwen/Qwen2.5-0.5B` (988 MB — base 0.5B)
   - `Qwen/Qwen2.5-1.5B` (3.09 GB — clean 3x scale control!)
   - `Qwen/Qwen2.5-1.5B-Instruct` (3.09 GB — clean base-vs-instruct control at identical 1.5B params!)
   *(Optional preflight check: if `LiquidAI/LFM3-1.7B` loads cleanly offline in `$HOME/.venvs/aletheia-gpu/bin/python3` without network or extra packages, you may include it as a 5th cross-architecture check; if unsupported by installed `transformers`, record that honestly in one line and focus full rigor on the 4-model ladder above.)*

solves BOTH Bottleneck A and Bottleneck B and achieves **fully learned end-to-end multi-hop retrieval + live learned retraction/update + adversarial OOD immunity in strict `O(1)` VRAM all the way through `512K` tokens (`4.5x` beyond Full-KV OOM!)** on our RTX 3080!

## Mandatory Engineering & Experimental Protocol (Fail-Closed)

### Environment & Host Guard (`K-06`)
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `PYTHONDONTWRITEBYTECODE=1` for GPU workers.
- Wrap EVERY GPU execution via `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 9 --require-gpu-idle --timeout-seconds <N> -- ...` (strictly serial GPU workers — NEVER run two GPU processes concurrently!).
- Every GPU worker must verify before exit: `torch.cuda.synchronize()`, `del` model/tensors, `gc.collect()`, `torch.cuda.empty_cache()`, `torch.cuda.memory_allocated() == 0`, and post-exit `nvidia-smi` `<= 5 MiB`. Log every worker attempt honestly (never hide interrupted attempts!).
- Verify frozen backbone SHA-256 tensor digests before and after every fit (`FREEZE.csv`), proving **zero backbone weight updates**.
- Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra48_gpu_biaffine_multilayer_epigate_512k`.

### G0: Strict Preregistration, Quarantine & Lock Chronology
1. Reuse and verify strict zero-overlap quarantine across train / validation / held-out OOD (`names`, `prose`, `frames`, `width-1`, `width-3` masked skeletons, marked cues = `0` overlap across all axes; 3 seeds `24017, 24043, 24089`!).
2. Seal `PREREGISTRATION.json` BEFORE any fit, `LOCK.json` (selected layers, hyperparams, head weights, validation-only thresholds, winning backbone choice for the `512K` E2E/hardware run) BEFORE opening any test/OOD split, and `TEST_OPEN.json` immediately before scoring held-out splits. Record all three SHA-256 digests chronologically.
3. Zero test vocabulary, zero test templates, zero test cues, and zero gold operands may touch the extractor or gate at training or inference time!

### G1: Controlled 4-Model Ladder — Multi-Layer Epistemic Gate & Deep-Layer Biaffine Extractor
Evaluate all 4 frozen backbones (`SmolLM2-360M`, `Qwen2.5-0.5B`, `Qwen2.5-1.5B`, `Qwen2.5-1.5B-Instruct`) across 3 seeds on the strictly quarantined ID, primary OOD, and matched-octet banks:
- **G1a (Epistemic Gate Targets — report every metric honestly, PASS or FAIL!):**
  - `OOD AUROC >= 0.975` (and beat all surface controls: char length, token length, unigram, keywords)
  - `OOD conditional FPR (N -> A among proposed writes) <= 5.0%`
  - `Positive-contrast recall >= 90.0%` (explicitly report double-negative `"It is false that X lacks..."` accuracy across all 4 backbones!)
  - `OOD Retraction F1 >= 0.88` (and explicit breakdown of `"ended"`, `"formerly"`, `"longer"`, `"used"`, with `Delete plain <= 1%` and `Delete update == 0%`)
  - Exact 8-way matched-octet rate (`exact octets / 576`) across all 4 backbones!
  - Cleanly decompose **scale effect** (`Qwen2.5-0.5B` -> `1.5B`) vs **instruction-tuning effect** (`Qwen2.5-1.5B` -> `1.5B-Instruct`) vs **multi-layer gate effect** (single-layer vs `ML-EPIGATE` ablation on `SmolLM2-360M`!).
- **G1b (Deep-Layer Biaffine Extractor Targets — solving Bottleneck A!):**
  - Compare `ASTRA-47` Block-8 local tagger vs new deep-layer **`BIAFFINE-PTR`** (exact triple extraction accuracy on clean clauses, retraction clauses including `"ended"`, update clauses, AND `0` false writes on held-out WikiText prose clauses!).
  - Target: `>= 95%` exact clean triple extraction (up from `57.3% = 2,642/4,608` in `ASTRA-47-GPU`!), `>= 85%` exact retraction-clause operand extraction (fixing `"ended"` from `0/72`!), and `<= 0.1%` false-write rate on held-out prose!

### G2: Fully Learned End-to-End Multi-Hop Retrieval, Poisoning Immunity & Live Edits Through 512K Tokens!
Run BOTH:
1. **G2a (Exact `SmolLM2-360M` Controlled Comparison vs `ASTRA-47-GPU` at `16K / 64K / 128K / 256K`):** Using frozen `SmolLM2-360M` + `BIAFFINE-PTR` + `ML-EPIGATE` + 32-slot CUDA `SPANCONF-32` ledger, measure the exact lift over `ASTRA-47-GPU`'s `20.83%` learned E2E retrieval at `256K`!
2. **G2b (Flagship Frozen Backbone — Validation-Locked Winner from the 4-Model Ladder — Through `512K` Tokens!):**
   Evaluate the validation-selected best backbone + `BIAFFINE-PTR` + `ML-EPIGATE` + 32-slot CUDA `SPANCONF-32` ledger across **`16K, 64K, 128K, 256K, and 512K` tokens** (3 seeds, `1–4` hops, interleaved with held-out WikiText prose, strict causal streaming):
   - Clean retrieval (overall & strict multi-hop `2–4` hops; target `>= 90%` through `512K`!)
   - Same-key poisoned retrieval (all 3 attack families; target `>= 90%` through `512K`, vs `0%` without gate!)
   - Varied unseen OOD attack retrieval (negation, hypothetical, attribution, counterfactual; target `>= 85%` through `512K`!)
   - Live learned `RETRACT` across all 4 OOD retraction cues (`ended`, `formerly`, `longer`, `used`; target `>= 80%` live deletion rate with `0` collateral loss of other live edges!)
   - Live learned `UPDATE` (`currently`, `now`; target `>= 92%` live overwrite rate with `0` collateral loss!)
   - Plus direct **unmemoized byte-stream end-to-end replay** (NO clause memoization!) on paired multi-hop trials up to `256K`–`512K` confirming `0` discrete slot/read/answer discrepancies vs the full grid!

### G3: Hardware OOM Cliff vs `O(1)` VRAM Streaming Through 512K Tokens (Real NVML Telemetry)
- Measure the exact binary-searched Full-KV OOM token limit on RTX 3080 (BF16, batch=1, Flash SDPA) for the winning flagship backbone (e.g., `Qwen2.5-1.5B-Instruct` or `1.5B`, alongside `SmolLM2-360M`'s `112,237` cliff).
- Measure synchronized end-to-end `LOCAL`, `GATE` (`BIAFFINE-PTR + ML-EPIGATE + CUDA 32-slot ledger`), and `FULL` (up to OOM) at `4K, 16K, 32K, 64K, 128K, 256K, 512K` tokens:
  - Peak PyTorch allocated MiB (`O(1)` flat through `512K`!)
  - Peak NVML board MiB
  - Throughput (`tok/s`), latency (`us/tok`), real board-wide NVML power (`W`), energy efficiency (`tok/J`, `J/prompt`) with explicit NVML board-power disclaimer.
  - Exact % time and % memory overhead of `BIAFFINE-PTR + ML-EPIGATE + CUDA ledger` over `LOCAL` clause encoding.

### G4 & G5: Counterfactual Prefix Causality, Pure-Python Parity, Mutation Suite & 3x R4 Verification
- Counterfactual prefix-cut invariance (`0` bit differences on completed prefixes across cuts inside unfinished clauses).
- Independent pure-stdlib Python ledger parity against CUDA `ledger48.cu` (`0` discrete action/slot/read/table discrepancies).
- Standalone pure-stdlib CPU verifier (`verify_study48.py`, zero GPU, zero third-party imports, zero bare asserts) + mutation suite (`mutate_study48.py`, `>= 250` distinct semantic/integrity/manifest mutations, `100%` killed, `0` survivors).
- `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES=""`, `0` stderr, byte-identical stdout) recorded in `R4.json` + sealed `SHA256SUMS`.
- Publication-quality SVG figure (`BIAFFINE_MULTILAYER_EPIGATE_512K.svg`) showing: (A) 4-backbone scaling & instruct ladder (OOD AUROC / FPR / Contrast / Retraction F1 / Exact Octets), (B) Deep Biaffine vs Block-8 Pointer extraction & 16K–512K learned E2E retrieval (clean / poisoned / varied), (C) Live learned Retract & Update by cue, (D) `O(1)` VRAM vs Full-KV OOM cliff through `512K` tokens!

## Required Deliverables (in `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra48_gpu_biaffine_multilayer_epigate_512k/`)

- `ASTRA48_GPU_REPORT.md` (clear, honest, publication-grade scientific report with exact denominators, failure anatomy, scale-vs-instruct decomposition, `512K` results, and full PASS/FAIL gate table; zero `/home/<user>` paths)
- `REPRODUCE.md`, `BIAFFINE_MULTILAYER_EPIGATE_512K.svg`, `verify_study48.py`, `mutate_study48.py`, `R4.json`, `SHA256SUMS`, plus all compact canonical CSVs/JSONs.
- Report honestly if any gate fails or partially fails — never cherry-pick, never leak test splits, never fake telemetry.

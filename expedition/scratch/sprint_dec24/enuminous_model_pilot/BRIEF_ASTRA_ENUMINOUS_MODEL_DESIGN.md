# Steelman & Preregister `enuminous` Model-Level / Fine-Tune Architecture (`LPI-420`, CPU-Only Design + Dry-Run Scaffold)

**STRICT CONSTRAINTS:**
- **CPU-ONLY!** Do NOT touch or allocate the GPU (another GPU job is currently holding the 8 GB RTX 4060). Run any Python checks with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`.
- **ZERO LABEL SMUGGLING (Law 5 Own-Terms-First + Stage A -> B):** Strip all vocabulary before transferring any operator into a neural layer, training objective, or post-training loop. If an `enuminous` idea belongs in an external verifier rather than inside weights, SAY SO honestly (`STRUCTURAL_OBSTRUCTION` for weight-level lifting) and focus model-level lifting ONLY on operators that genuinely improve representations, optimization, invariance, calibration, or closed-loop post-training!
- **WEIGHTS=0 in `expedition/`:** Stage any future checkpoints under `[REDACTED_SECRET:unix_home_path]/hf-releases/`, never inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.

## User Directive (`LPI-420`)
Apply `enuminous`'s work on a **model level** to create a custom model / fine-tune out of it (`enuminous` expressed interest in this but did not have local GPU hardware/compute to run it himself). Target hardware: our local **NVIDIA RTX 4060 Laptop (8 GB VRAM, 31 GiB RAM)**, targeting a verified, reproducible custom model or fine-tune that can also be evaluated through `enuminous`'s own **Zoo** audit system and published cleanly (with full attribution + license compliance) to Hugging Face (`ahrazzle/...`).

## Step 1 — Law 1 Active Portal Re-Entry (T⁰ Primary Sources)
Read the existing `enuminous` excavation and primary code (do NOT guess from repo names):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/ENUMINOUS_ALL_197_REPOS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/ENUMINOUS_PORTFOLIO_MAP.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/ENUMINOUS_CROSS_POLLINATION_AND_ZOO.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/INBOUND_DECODE_FIBER_LINEAGE_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/SOP27_WHY_PEEL_DECODE_FIBER_LINEAGE.md`
- Actual source code inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/clones/` (`RSI`, `Rotation`, `EFMW`, `EFMW-FULL`, `Tortoise`, `MMP`, `Zoo`, and any other cloned repos).
- Scan `ENUMINOUS_ALL_197_REPOS.md` for ANY additional ML/model/training/finetune/RL/geometry/compression/reasoning repos among the 197 that were not yet deeply inspected for model-level lifting! If 2–4 high-signal permissive-license repos (`MIT`/`Apache-2.0`/`BSD`) stand out as directly model/finetune-relevant, fetch their key files (`gh api` or shallow read-only clone into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/extra_refs/`) and inspect their exact equations & licenses!

## Step 2 — Local Model & Toolchain Inventory (CPU-Only)
With `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, inspect:
- Cached base models in `~/.cache/huggingface/hub/` and `[REDACTED_SECRET:unix_home_path]/hf-releases/` (sizes, architectures, exact local snapshot paths — e.g. `LFM3-1.7B`, `Gemma-4-E4B-IT`, `Qwen`, `SmolLM`, `Pythia`, etc.)
- Installed packages in `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` (`torch`, `transformers`, `peft`, `bitsandbytes`, `trl`, `datasets`, `accelerate`, `triton`, `scipy`, etc.).
- Local datasets cached in `~/.cache/huggingface/datasets/` or `[REDACTED_SECRET:unix_home_path]/hf-datasets/`.

## Step 3 — Law 5 Stage A -> B Extraction, `SOP-19` Interposition & `SOP-27` Why-Peel
1. Extract the exact mathematical operators from `enuminous`'s highest-signal repos (e.g., `RSI` verifier-gated recursive self-improvement / rejection-sampled or curriculum-gated post-training, `Rotation` continuum/gauge/curvature operators, `EFMW`/`EFMW-FULL` coherence/wave/fiber operators, `Tortoise` leakage-free temporal/state-separation dynamics, `Zoo` decode-fiber invariance & multi-lineage generalization penalties, plus any hidden gems from the 197 repos).
2. Run `SOP-19` interposition:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "LPI-420 enuminous model-level operators" --text "<bare operators>" --json`
   against our 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`, `math0`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma`).
3. Apply `SOP-27` Why-Peel + T1–T4 sieve: explicitly distinguish:
   - Operators that belong **inside model weights / layers / loss / post-training loop** (`MODEL_LEVEL_TRANSFER`), vs
   - Operators that are purely **evaluation / orchestration wrappers** (`WRAPPER_ONLY_OBSTRUCTION` — still useful as training/eval gates like `Tortoise` leakage guard + `Zoo` multi-lineage eval, NOT faked as neural layers!).

## Step 4 — Design 3 Concrete, Falsifiable 8 GB VRAM Blueprints + Scaffold #1 Pilot
Produce 3 pairwise-distinct, high-value blueprints runnable on a single 8 GB RTX 4060:
- **Blueprint A (Fine-Tune / Post-Training on Strong Cached Base Model):** e.g. QLoRA/LoRA/adapter fine-tune of a cached `0.5B–4B` base model incorporating `enuminous`'s strongest exact operator(s) (loss/regularizer, custom residual/gauge/fiber layer, or verifier-gated `RSI` closed-loop post-training with `Tortoise` leakage guard + multi-lineage held-out eval + `Zoo` invariance battery).
- **Blueprint B (Custom Compact Architecture / Specialist Micro-Model from Scratch):** clean custom neural architecture (`~1M–25M` params, trains in `< 20 min` on 8 GB VRAM) baking `enuminous`'s exact mathematical operator(s) natively into the forward pass vs a strictly parameter-matched standard Transformer / ResNet control on exact algorithmic/dynamical/language benchmarks.
- **Blueprint C (Cross-Pollination Braid Model, `SOP-22b`):** fusing `enuminous`'s strongest model-level operator with our own verified inference/quantization/continuum work (e.g. `SphereMap` LUT4 quantization-aware / decode-fiber-invariant fine-tune or `LFM3`/`Dory`/Hadamard-orthogonal geometry) so the result BOTH advances `enuminous`'s thesis AND strengthens our own inference stack, AND can be directly audited by `enuminous`'s Zoo!

For EVERY blueprint give:
- Exact bare mathematical equations (forward pass / objective / update rule)
- Exact base model / parameter count / VRAM peak estimate (`<= 6.5 GiB`) / wall-clock estimate (`<= 35 min` Stage 1)
- Exact matched control arm (same compute, same seed, same data, zero leakage)
- Exact held-out multi-lineage eval (explicitly satisfying `>= 3` disjoint lineages so it passes `enuminous`'s lineage gate!)
- Exact falsifiable **Stage-1 Kill Gates** (Promotion threshold AND Kill threshold)
- Exact license provenance (MIT / Apache-2.0 only for any borrowed code; zero unlicensed `MMP` code copied!) & Law-4 novelty tag (`N0`/`N1`/`N2`).

Then pick the **#1 highest-EV pilot** (recommend which one to run FIRST on GPU as soon as `GPU_STRIKE24` + `kernels#83` finish) and scaffold a clean, self-contained runner under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/pilot_stage1.py`
Verify `pilot_stage1.py --dry-run` (CPU-only, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) passes all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with zero bare `assert`s, confirms exact dataset/model paths, logs deterministic config SHA-256, and verifies matched control parity!

## Step 5 — Mandatory `SOP-12` Disk-Backed Updates (Atomic, Zero Drop)
1. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`: append **`LPI-420`** (`ALIVE`, concise summary, operators, kill gates, pointers).
2. Append 1 valid JSON line to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (`id: "LPI-420"`, `status: "ALIVE"`, exact ISO UTC timestamp).
3. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`: add the `LPI-420` Stage-1 pilot row AND archive/close at least 1 already-completed/shipped open row 1-for-1 so the open WIP count stays strictly **`<= 25`**! Verify exact open WIP count after editing.
4. Append a clean SHA-256 preregistration entry for `LPI-420` Stage-1 pilot (hashing the spec + `pilot_stage1.py`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`, and add a short cross-reference in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`.

## Output
Write the complete blueprint & preregistration report (`<= 120 lines`, crisp, exact math, no fluff) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/ASTRA_ENUMINOUS_MODEL_BLUEPRINTS.md`
First line: `# LPI-420 ENUMINOUS MODEL-LEVEL DESIGN: READY_FOR_STAGE1_GPU` (or `BLOCKED` with reason).
Include:
1. Top `enuminous` model-level exact operators vs wrapper-only obstructions (T1–T4 table)
2. Local cached models & packages inventory
3. Summary comparison table of Blueprints A, B, C (math, control, multi-lineage eval, VRAM/time, kill gate, license)
4. Recommended #1 Pilot + `pilot_stage1.py --dry-run` R4 3-mode verification + SHA-256
5. `SOP-12` ledger/queue/preregistration confirmation (exact open WIP count `<= 25`).

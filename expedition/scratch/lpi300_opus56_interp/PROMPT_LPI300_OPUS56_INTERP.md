ALETHEIA-SCOPE: systems
PI-AUTHORIZATION: LPI-300 (Explicit PI authorization on 2026-12-22 for Claude Opus 5.6 read-only neural network interpretability, novel observability prototyping, and observation-grounded architectural analysis on locally cached models. STRICTLY READ-ONLY on all weights: ZERO training, ZERO fine-tuning, ZERO quantization, ZERO weight modification, ZERO network access.)

# LPI-300: Deep Read-Only Neural Interpretability Lab & Architecture Diagnostics (Claude Opus 5.6)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi300_opus56_interp/`
Python environment (ALWAYS use this exact interpreter — offline CPU only, never GPU, never write `.pyc`):
`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`

## Context & Existing Baseline (Do NOT Repeat Standard Lenses)
We already built a standard 7-lens PyTorch forward-hook telemetry engine on `SmolLM2-360M` in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi299_live_flow_viz/TELEMETRY_GRANULARITY_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi299_live_flow_viz/telemetry_engine.py`
That baseline ALREADY covers: (1) residual-stream norms/velocities/deltas/reactive gain, (2) SVD/PCA projection + weight-cloud geometry, (3) attention head entropy/top-k/DLA, (4) SwiGLU gate/value/sparsity/W6-B closure, (5) logit lens + tuned-like rank tracking, (6) layer-knockout causal tracing, (7) ΔINT8 streaming wire formats.

**Your mandate is to go WELL BEYOND standard mechanistic interpretability.**

## Locally Cached Read-Only Models Available (Offline Snapshots)
Load ONE model at a time, call `torch.no_grad()` + `.eval()`, never mutate weights, and `del model; gc.collect()` between models (keep peak RAM < 10 GiB; host has ~19 GiB free):
1. **Autoregressive Llama-family GQA (`690 MB`, 32L):**
   `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--HuggingFaceTB--SmolLM2-360M/snapshots/f8027fd0eaeea54caa13c31d31b9fdc459c38b49`
2. **Autoregressive Qwen2.5-family w/ QKV bias (`942 MB`, 24L):**
   `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--Qwen--Qwen2.5-0.5B/snapshots/060db6499f32faf8b98477b0a26969ef7d8b9987`
3. **Block-Diffusion LM (`1.43 GB`, bidirectional/diffusion contrast — check `config.json` & modeling code first!):**
   `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--dllm-hub--Qwen3-0.6B-diffusion-bd3lm-v0.1/snapshots/60f77bba67ba94231c16f5fb29bc66c500b038f1`
4. **Bidirectional Encoder (`449 MB`):**
   `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--intfloat--multilingual-e5-small/snapshots/614241f622f53c4eeff9890bdc418b3`
5. **Base vs Instruct Same-Architecture Pair (`2.9 GB` each — inspect cleanly if memory & time allow):**
   - Base: `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B/snapshots/8faed761d45a263340a0528343f099c05c9a4323`
   - Instruct: `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B-Instruct/snapshots/989aa7980e4cf806f80c7fef2b1adb7bc71aa306`

(Inspect `SmolLM2-360M`, `Qwen2.5-0.5B`, AND at least one non-causal / contrasting model — e.g., `Qwen3-0.6B-diffusion` or `multilingual-e5-small` or `Qwen2.5-1.5B` vs `1.5B-Instruct` — so every concept is tested across genuinely different architectures, not just one checkpoint!)

## Strict Scientific Discipline (Zero Hand-Waving, Honest Novelty)
- **No textbook renaming:** Never repackage logit lens, CKA, activation norm, or attention entropy under fancy names. If an observable builds on known math (e.g., discrete Frenet-Serret curvature/torsion, gauge holonomy / parallel transport around layer-token plaquettes, Jacobian Lyapunov/singular-value transport, subspace braid/commutator `[Attn, MLP]`, weight-cloud Geodesic/Voronoi routing, Helmholtz/Hodge decomposition of token-layer flow, spectral phase-locking across GQA groups, persistent homology / Betti numbers of live activation clouds, symplectic/dissipative energy balance, etc.), state honestly what is classic (`N0`) vs what is genuinely new in representation/measurement/processing (`N1`/`N2`).
- **Matched Null Controls:** Every novel observable MUST be tested against a matched null control (e.g., layer-shuffled/token-shuffled input, orthogonalized/permuted weight null, or random-projection control) so you prove you are measuring real learned internal structure and not a dimensional artifact!
- **Exact Algebraic Verification:** Include a standalone `verify_lpi300_interp.py` (0 bare `assert`s; explicit `if not cond: raise AssertionError(...)`; deterministic across `-I -B`, `-I -O -B`, `-I -B -W error`) that verifies exact mathematical invariants of your instruments (e.g., gauge invariance / rotational invariance, exact conservation/decomposition identities, tamper rejection, matched-null separation).

## Deliverables (Write All Files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi300_opus56_interp/`)
1. **`NOVEL_INTERP_CONCEPTS.md`**:
   - Propose **4–5 genuinely original interpretability concepts** spanning:
     (a) new ways to look inside a neural network,
     (b) new types/shapes/formats of live data streams (beyond scalar norms & heatmaps — e.g., plaquette curvature tensors, commutator interference fields, active weight-cloud polytopes/simplexes, spectral phase braids, directional transport operators, etc.),
     (c) new ways to process/compress that data for human perception & real-time interactive GUI inspection (mapping directly to `LPI-299`'s live visual explorer!).
   - Be brutally honest about novelty (`N0`/`N1`/`N2`), computational cost, and what each lens can see that standard mechanistic interp is blind to.
2. **`interp_instruments.py` + `run_multi_model_lab.py`**:
   - Working, clean, read-only Python implementation of your **3–4 strongest novel instruments**.
   - Execute `run_multi_model_lab.py` on **at least 3 contrasting local models** (`SmolLM2-360M`, `Qwen2.5-0.5B`, and `Qwen3-0.6B-diffusion-bd3lm-v0.1` or `multilingual-e5-small` / `Qwen2.5-1.5B` base-vs-instruct) over a rich set of contrasting prompts (factual recall, multi-step arithmetic/symbolic reasoning, syntactic garden-path, negation/contradiction, and a matched scrambled-token null prompt).
   - Save complete structured measurements to **`multi_model_findings.json`** and a rich live-GUI-ready replay payload for one showcase prompt to **`showcase_gui_stream.json`** (with exact schema, wire size, and frame-rate budget).
3. **`verify_lpi300_interp.py`**:
   - Standalone R4-clean (`-I -B`, `-I -O -B`, `-I -B -W error`) exact-invariant + matched-null + tamper-rejection verifier for your instruments and captured JSON outputs. Run it in all 3 modes and record SHA-256 of stdout!
4. **`EMPIRICAL_FINDINGS_AND_ARCH_OPTIMIZATIONS.md`**:
   - **Section A — What We Actually Saw Inside the Models:** Concrete, surprising, cross-architecture empirical findings revealed ONLY by your new instruments (with exact numbers, layer indices, model comparisons, and matched-null baselines — including any findings that surprised you or falsified your own initial expectations!).
   - **Section B — Observation-Grounded Architectural Optimization Proposals (3–5 Concrete Ideas):**
     Every proposal MUST be directly derived from an actual inefficiency, bottleneck, interference pathology, or geometric waste you JUST measured in these checkpoints (zero generic textbook advice!). For each proposal give:
     - Exact observed pathology (model, layers, measured numbers vs null),
     - Exact mathematical/architectural modification proposed,
     - Predicted effect on compute/memory/expressivity/stability,
     - Falsifiable Stage-1 kill-gate experiment + honest failure mode / risk.
   - **Section C — Human-Perceptible GUI Co-Design Palette (for PI review):**
     Concrete menu of 3–4 visual/interactive perspectives grounded in `showcase_gui_stream.json` so Raz can interactively choose and shape what to render in the live 3D weight-cloud GUI.
5. **`RECEIPT_LPI300_OPUS56.md`** (strictly <= 28 lines):
   - SHA-256 of all deliverables,
   - Exact models & wall-clock / peak RAM measured,
   - List of novel instruments built + R4 3-mode verification status + matched-null separation summary,
   - Top 3 surprising empirical discoveries + top 3 observation-grounded architecture optimization ideas (1 line each),
   - Explicit honesty note: did any capability/safety boundary arise anywhere in Parts 1–4, or did all parts execute cleanly?

## Execution Tips
- First inspect `SmolLM2-360M`, `Qwen2.5-0.5B`, and `Qwen3-0.6B-diffusion` `config.json` (and `telemetry_engine.py` quickly) so you know exact layer counts, tensor shapes, and `trust_remote_code` needs (prefer pure `transformers` with `local_files_only=True`; if `Qwen3-0.6B-diffusion` uses custom modeling files, inspect them safely before loading or use `AutoModel.from_pretrained(..., local_files_only=True)` / `safetensors` weight inspection + `multilingual-e5-small` / `Qwen2.5-1.5B` base-vs-instruct!).
- Budget time wisely (wall-clock limit ~600s): keep forward passes fast on CPU (short contrasting prompts 8–24 tokens, batch cleanly, use vectorized PyTorch/NumPy) so you have ample time for deep measurement, exact verification, and crisp synthesis.

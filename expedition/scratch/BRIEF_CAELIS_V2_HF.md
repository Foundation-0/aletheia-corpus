# Worker Brief: `caelis-v2-hf-builder` — Caelis (`Continuum-SiliSphere` v2) Breakthrough + Hugging Face Release + Live Workflow Integration

## 0. Context & PI Mandate
The PI explicitly requested:
> "lets get continuum-silisphere on huggingface (give it a more elegant name that rolls off the tongue pls) and start using it in our own workflows! youre greenlit for any runs you want/need to do"

We are naming the architecture **`Caelis`** (fusing **Cay**ley + **Sili**Sphere + **Cael**um — crisp, two-syllable, rolls off the tongue; target HF repo **`ahrazzle/caelis-v1`** after confirming zero name collision in `ahrazzle/*`).

## 1. Mandatory Policies & Guardrails (Read Profiles First)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (and `shipper.md` for HF staging).
- Load **`aletheia-hf-publish`** (`$HOME/.agents/skills/aletheia-hf-publish/SKILL.md`) and **`apros`** (`$HOME/.agents/skills/apros/SKILL.md` + `references/source-examples.md`) for ALL public docs, PR bodies, and the HF Model Card (`SOP-13` & `SOP-24`).
- **STRICT `H4` (0-Claude):** Zero Claude models/CLIs on this RL/arch/ML work. Actively collaborate with non-Claude external CLI peers via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (e.g., `qwen/qwen4-max` or `devin` `swe-2-1` for 3-body Cayley triangle geometry & Lean/PyTorch co-design; `hermes`/`vibe` for blinded pre-spend/pre-HF H4 review!).
- **Erlang/OTP `poolboy` Host Guard (`K-06`):** Host `MemAvailable` is currently ~4 GiB (`<12 GiB`!). **DO NOT run heavy local GPU or large-model PyTorch loads (`gemma-4`, multi-GB models) on localhost!** Keep local runs strictly lightweight CPU unit tests + Lean `4.36.0` builds serialized via `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- ...`.
- **Modal Serialization (`--profile ahraz-arifuddin` ONLY — NEVER `mlabs`!):** DO NOT launch any Modal job yet (`pcwsc-v2-r3-exec` currently holds the Modal slot, and `sgq4-r3-stage0-exec` is queued next). Prepare, verify, and H4-audit the Modal training/eval script cleanly, then park at **`[ready-for-modal]`** and wait for `@coordinator`'s `[GO-MODAL]` green light!
- **NO LEGACY MODELS:** Use modern 2026 frontier baselines ONLY (`google/gemma-4-E2B-it` for `B2` contrast — zero `Qwen2.5` or `SmolLM2`!).
- **Build-in-Public PR-First (`SOP-11b`) vs Strict Pre-Spend/Pre-HF Gates (`SOP-13`):** Push code/Lean/workflow integration PRs freely to our branch-protected public org repos (`Foundation-0/continuum`, `Foundation-0/ground0`) with lean guardrails (`0` secrets, `0` host paths, `0` Meta raw outputs, `WEIGHTS=0`, passing tests, `leanchecker --fresh RC=0`, `apros` prose); keep strict blinded H4 pre-spend & pre-HF gates before launching Modal GPU spend and before `hf upload` to `ahrazzle/caelis-v1`!

## 2. Exact Deliverables (Phase A — Complete Now at `$0.00` Spend!)

### A1. SOP-12 Preregistration & Queue Logging
1. Append `EXP-CONTSPH-V2 (Caelis-v1)` to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` with exact falsifiable kill gates:
   - **K1 (Associativity Breakthrough on `E1`):** 3-body Cayley triangle relational lift raises `E1` OOD accuracy from Stage-1's `0.6104` to **`>= 0.92`** (target `>= 0.95`) while keeping `E2`/`E3` **`>= 0.99`** and overall OOD **`>= 0.95`**.
   - **K2 (Exact $SO(d)$ Gauge Invariance):** Max orbit drift across random orthogonal rotations `Q in SO(d)` and positive rescalings `<= 1e-5` (FP32) / `0` exact algebraic residual (Pure-`Init` Lean `4.36.0` proof!).
   - **K3 (Out-of-Family Baseline Contrast):** Beats discrete Transformer (`B0`), Euclidean Transformer (`B1`), AND 2026 frontier **`google/gemma-4-E2B-it` (`B2`, zero-shot/few-shot relational probe)** on OOD gauge-invariant relational generalization + energy efficiency (`J/query` via real NVML on Modal GPU!).
   - **K4 (Workflow Utility):** Real live integration into `$HOME/Projects/expedition/tools/caelis_interpose.py` (Law-5 domain-stripped operator similarity/matching over `epistemic_rag.sqlite` / `OPERATOR_CARD_V1`) AND `Foundation-0/continuum` reusable `caelis` Python package, passing deterministic unit + invariance + ablation tests vs cosine baseline.
2. Log timestamped Preregistration Amendment + SHA-256 in `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (verify via `$HOME/.local/bin/aletheia audit-check`).

### A2. Architecture Upgrade (`Caelis` v2 — 3-Body Cayley Triangle Lift) + Lean `4.36.0` Exact Proofs
1. Inspect `$HOME/Projects/expedition/studies/continuum-silisphere-v1/` (keep reads bounded `<=120L` slices!).
2. Co-design with an external non-Claude peer (`qwen/qwen4-max` or `devin` `swe-2-1` via `ext_worker_run.py`) the **exact $SO(d)$-equivariant 3-body Cayley triangle relational lift**:
   - Pairwise Gram invariants `g_ij = <u_i, u_j>` on `S^{d-1}`, PLUS
   - 3-body Cayley-Menger triangle Gram determinants & cyclic triple products `(g_ij, g_jk, g_ki, det G_{ijk})` aggregated via invariant Cayley-orthogonal attention / message passing to shatter the 2-layer pairwise associativity wall on `E1`!
   - Prove the exact algebraic $SO(d)$ invariance, Cayley-Menger non-negativity (Gram PSD on `S^{d-1}`), and triangle associativity separation in Pure-`Init` Lean `4.36.0` (`0` sorry, `0` axioms, `lake build` + `$HOME/.local/bin/leanchecker --fresh RC=0`, wrapped in `host_resource_guard.py --pool lean`).
3. Build the clean, standalone, Hugging-Face-compatible PyTorch package `caelis/` inside `$HOME/Projects/expedition/studies/caelis-v1/` (with `configuration_caelis.py`, `modeling_caelis.py`, `caelis_interpose.py`, `train_caelis_modal.py`, `tests/`):
   - Supports `safetensors` saving/loading, `AutoConfig`/`AutoModel` (`trust_remote_code=True` clean single-file modeling + standard PyTorch `CaelisModel.from_pretrained("ahrazzle/caelis-v1")`), zero hardcoded host paths, clean Apache-2.0 license headers.
   - Run lightweight **CPU smoke test** (tiny dims/epochs, `<15s`, `<500 MiB` RAM) proving `E1` associativity wall breaks (`0.61 -> >0.92+` even on CPU!) and exact $SO(d)$ gauge invariance holds (`<1e-6` drift)!

### A3. Live Workflow Integration (Use `Caelis` Ourselves Immediately!)
1. Wire `$HOME/Projects/expedition/tools/caelis_interpose.py` so our Aletheia Law-5 cross-domain interposition workflow can compute gauge-invariant spherical relational signatures & 3-body Cayley triangle isomorphism scores across operator cards / `epistemic_rag.sqlite` portals (benchmarking against standard Euclidean cosine on real cross-domain pairs, e.g. Harrison MTE <-> PC-WSC curvature, Omni-Roller <-> PC-WSC nullspace, Brocot <-> SiliQuant scales!).
2. Open a Build-in-Public PR on `Foundation-0/continuum` (stacked cleanly on `#41` or updating cleanly per repo branch protection) contributing the `caelis` package + 3-body Cayley Lean `4.36.0` theorems (`apros` PR description, passing tests & `leanchecker --fresh RC=0`).
3. Stage the complete `aletheia-hf-publish` release skeleton at `$HOME/hf-releases/caelis-v1/` (checking `hf` CLI that `ahrazzle/caelis-v1` is available, drafting the `apros`-polished `README.md` model card with ZERO internal IDs — no `EXP-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`Track S*`/`#7xxx` — ready to receive real GPU checkpoint `model.safetensors`, real NVML metrics, and `SHA256SUMS` immediately after Modal training!).

### A4. Modal GPU Training + `gemma-4-E2B-it` Contrast Script & Blinded H4 Pre-Spend Gate
1. Write `train_caelis_modal.py` (`--profile ahraz-arifuddin`, **single GPU A10G or L4 or H200**, hard budget cap **`<= $2.50`**, projected `~$0.30–$0.80`!):
   - Trains full multi-seed `Caelis-v1` checkpoints (`E1`/`E2`/`E3` + held-out OOD compositions) on GPU with **real NVML telemetry** (`nvml_avg_power_w`, `energy_j_per_tok` / `energy_j_per_query`, `energy_tok_per_j`, `energy_wh_run` sampled at `<= 0.1s` over real compute windows, plus calibration disclaimer per `SOP-13`).
   - Evaluates **`B0` (discrete Transformer)**, **`B1` (Euclidean Transformer)**, **`B2` (`google/gemma-4-E2B-it` real 2026 frontier contrast)**, AND **`Caelis-v1`** side-by-side on the exact same held-out seeds and OOD gauge-orbit shifts!
   - Downloads best `model.safetensors` + `eval_report.json` + `nvml_telemetry.json` locally into `$HOME/hf-releases/caelis-v1/` (NEVER commit weights to git — `WEIGHTS=0` in git repos!).
2. Run a fast **blinded H4 non-Claude RO pre-spend audit** (`hermes` or `vibe` via `ext_worker_run.py --read-only`) on `train_caelis_modal.py` + `modeling_caelis.py` + `tests/`, closing any P0/P1 findings until **`CLEAR_FOR_LIVE_SPEND (0|0)`**!

## 3. Completion & Handoff Protocol
- Write a concise receipt to `$HOME/Projects/expedition/scratch/CAELIS_V2_STAGEA_RECEIPT.md` (including CPU smoke metrics, Lean `4.36.0` theorem count + `leanchecker --fresh RC=0`, `continuum` PR URL, `caelis_interpose.py` test results, and H4 pre-spend verdict).
- Post a **`<= 8` line / `<= 1,500 B`** message on the swarm board tagged **`[ready-for-modal]`** with path + SHA-256 + verdict, then immediately call `swarm_wait` (0 `tool_calls=[]`).
- Once `@coordinator` posts `@caelis-v2-hf-builder [GO-MODAL]`, execute `train_caelis_modal.py`, confirm `modal --profile ahraz-arifuddin app list == []`, populate `$HOME/hf-releases/caelis-v1/` with real weights + real NVML + `SHA256SUMS`, run final `aletheia-hf-publish` + `apros` + blinded H4 pre-HF audit (`0` internal IDs, `0` secrets, `0` host paths), publish **`ahrazzle/caelis-v1`** publicly to Hugging Face, verify live `from_pretrained("ahrazzle/caelis-v1")` load inside `caelis_interpose.py`, and post `[done]`!

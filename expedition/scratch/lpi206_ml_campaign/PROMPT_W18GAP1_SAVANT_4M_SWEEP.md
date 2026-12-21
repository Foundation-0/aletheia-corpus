# W18-GAP1 — 4M-Context Uncaptured-Work Sweep (`math0` + `Moissanite-Labs`) & Drop-In Consumer HF Blueprint (`opencode/subq-savant-1.4-free`)

## Mission (Read-Only Deep Synthesis — Maximize 4M Context!)
This is a **100% read-only audit & blueprint synthesis** (DO NOT commit, push, open PRs, or mutate any repos or HF Hub!). You have a 4M-token context window — use it to cross-reference our entire recent `expedition/scratch/` work against live GitHub repos + open PRs so ZERO verified work is left stranded and we have a concrete engineering plan for genuinely consumer-useful drop-in HF releases (`LPI-224`).

## Part 1 — Uncaptured Math Work Audit (`Foundation-0/math0` & `Foundation-0/continuum`)
1. Inventory ALL recent verified math artifacts, Lean 4 proofs, exact-$\mathbb{Q}$ certificates, and portal analyses in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` (especially Dec 15–21: DAZE / `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-18` & `12-19`, Jacob Budnitz, Goldbach-Proofs, Collatz cycle bound, `matmul-explicit-schemes`, `murph`/`claude-conjecture-01`/`tractacus5152`, `bsd-further`, Hasse–Weil, `yuj1r0`, Belyi-Syzygy, holospheric inversion, `autoprize`, etc.).
2. Cross-check against `Foundation-0/math0` and `Foundation-0/continuum` (`gh pr list --state all --limit 100` + `origin/main` file tree).
3. Classify every verified item into:
   - `CAPTURED_MAIN` (merged on `main`, cite path/commit),
   - `CAPTURED_OPEN_PR` (in an open PR, cite PR #),
   - `STRANDED_NEEDS_PR` (verified finding/proof/cert in `scratch/` NOT yet in `math0` or `continuum` — give exact local file paths, SHA-256, theorem/result summary, and target repo/folder!).

## Part 2 — Uncaptured ML / Interpretability / Optimization Work Audit (`Moissanite-Labs/*`)
1. Inventory ALL recent verified findings in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/` and recent `scratch/portals/` (`W1..W18`, Two-Cathedral Gate, L24–27 Gate-Switch vs Value-Brake, `W18-A5C` extended `0.35–1.00` 2-bit clipping, `lxe/ferrite`, `lxe/mgx`, `lxe/qfnx`, `lxe/q4x`, `nanogpt-speedrun`, `muat`, `FERN-Looped-LM`, `cops`, `weird-silicon`, `platonic-manifold`, `pretrain-index`, `NoModem`, etc.).
2. Cross-check against live `Moissanite-Labs/{interp,quant,train,kernels,stack,loop,sense,glimmer,gemma,qing}` (`origin/main` + open PRs).
3. List every `STRANDED_NEEDS_PR` artifact with exact target repo (`interp` vs `quant` vs `train` vs `kernels` vs `stack` vs `loop`), exact file path, and 1-line PR scope.

## Part 3 — Concrete Drop-In Consumer HF Model Blueprint (`LPI-224` Cure!)
Raz rightly called out that uploading custom-format 60 GB models (like `Muse-Glimmer-1.5-30B-Dyadic-mlabs`) that require custom loaders and don't fit consumer cards offers zero value.
Cross-reference our verified `Moissanite-Labs` math/quant/inference optimizations (`quant` Hessian/Woodbury conditioning, `L27 W_down` extended clipping, `qfnx`/`ferrite`/importance-matrix GGUF `imatrix`, `compressed-tensors` / `AWQ` / `GPTQ` / `MLX` standard formats, and `W18-R3B`'s audit if already written!) to design **3 concrete, immediately buildable, 100% drop-in consumer HF flagship releases** (starting with **Muse Glimmer 1.5 30B**!):
- For EACH blueprint specify:
  1. Target base model + exact standard drop-in format (`GGUF` via `llama.cpp` / `Ollama` / `LM Studio` with custom Moissanite calibration `imatrix` + circuit-aware per-tensor bit-mix; OR `vLLM` `compressed-tensors` W4A16/FP8; OR `MLX` 4-bit for Apple Silicon).
  2. Exact download size (GB) & peak consumer VRAM (fitting 8 GB / 16 GB / 24 GB consumer GPUs or 16–32 GB unified memory!).
  3. Exact Moissanite-Labs scientific technique applied *inside* the standard format (so ZERO custom loader code is needed, yet real perplexity/KL/benchmark quality beats stock naive quantization at the SAME bit width & download size!).
  4. Exact falsifiable benchmark comparison (`naive GGUF/AWQ` vs `Moissanite calibrated drop-in` at matched byte size, throughput tok/s, VRAM MiB, and held-out perplexity/math/code accuracy).
  5. Exact compute requirement (local CPU/GPU vs cloud credits needed) so Raz can greenlight cleanly.

## Outputs
1. Write full report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18GAP1_UNCAPTURED_AND_HF_BLUEPRINT.md`.
2. Write strictly **`<= 18 lines`** receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18GAP1_SAVANT_4M.md` summarizing: stranded math count + top items, stranded ML/interp count + top items, top 3 drop-in consumer HF blueprints (sizes + formats + expected consumer win), and report path.

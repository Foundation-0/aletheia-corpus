# Assignment: SiliGoedel Public Hugging Face Release (`SOP-13` + `SOP-11b`)

## PI Directive
- Publish **`SiliGoedel`** (our `7.40 GiB` local 8GB Lean prover) to public Hugging Face under namespace **`ahrazzle/...`** following **`aletheia-hf-publish` (`SOP-13`)** and **`SOP-11b` (Publish-First `[PRE-AUDIT / LIVE-PREVIEW]` -> Concurrent Blinded Audit)**.
- PI has already GREENLIT paid HF Jobs (`$150` credits, `ahrazzle` / `M-Labs`) if quantization/packing needs a short GPU job; prefer zero-cost reuse if the verified artifact already exists locally!

## Mandatory Pre-Read
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` (and `references/RESEARCH_MODEL_CARD_TEMPLATE.md` + `scripts/publish_hf_artifact.sh`) and `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md` (`<=120L` slices).

## Required Execution Steps
1. **Locate Existing `SiliGoedel` Artifacts & Recipes (`$0` Audit First):**
   - Search `$HOME/hf-releases/`, `$HOME/.cache/`, `$HOME/Projects/expedition/` (`cartography/`, `scratch/`, `repos/`, `studies/`), and `ahrazzle/*` on HF (`hf` CLI) for all `SiliGoedel` / `Goedel` checkpoints, quantization receipts, Lean benchmark numbers, NVML telemetry, and model cards.
   - Determine cleanly which case holds:
     - **Case A (Weights/Archive Already Built Locally):** Verify exact SHA-256, `sili-vertical` / runtime load & Lean proof parity + Reddit 3-pass Cold/Warm/Soaked + real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + disclaimer) under `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle`.
     - **Case B (Only Recipe/Spec Exists; Weights Not Packed Yet):** Check upstream Goedel-Prover model repo & license on HF (`hf` CLI), verify exact quantization/packing recipe (`7.40 GiB` target for 8 GiB RTX 3080), and either run the clean packing pipeline locally (if `<31 GiB` RAM safe via `host_resource_guard.py`) OR launch a bounded, preregistered, low-cost HF Job (`rtx-pro-6000 $2.75/hr` or `h200 $5/hr`, `<=$8` cap, auto-teardown!) that quantizes, verifies exact parity & Lean smoke proof, and outputs the verified release staging bundle.
2. **Stage Under `$HOME/hf-releases/` (`SOP-13`, `WEIGHTS=0` in `expedition/`):**
   - Stage complete HF repo under `$HOME/hf-releases/<SiliGoedel-repo-name>/`:
     - Clean `README.md` model card following `RESEARCH_MODEL_CARD_TEMPLATE.md` with **ZERO internal IDs** (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`), **ZERO host paths**, **ZERO secrets**, explicit upstream license + attribution, honest Law-4 scope & caveats, real NVML power/energy telemetry + disclaimer, and **`[PRE-AUDIT / LIVE-PREVIEW]`** status banner (`SOP-11b`).
     - Reproducible inference/verify script + `SHA256SUMS` + verified `publish_hf_artifact.sh` check + `audit-check --safety-scan` (`0` secrets, `0` host paths, `0` internal IDs).
3. **Publish Live to `ahrazzle/...` (`SOP-11b`) & Hand Off for Concurrent Blinded Audit:**
   - Once fast local hygiene/integrity (`SHA256SUMS`, `3x -I` verify script, `audit-check`, `0` internal IDs/host paths/secrets, real verified weights + parity) PASSES, upload to public HF **`ahrazzle/<SiliGoedel-repo-name>`** using `hf` CLI / `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (0 `/usr/bin/python3`!) and verify live commit SHA + `100%` file parity on HF!
   - If blocked on missing upstream weights or license issue, STOP cleanly and report the exact blocker with zero guesswork.
4. **Receipt & Clean Handoff:**
   - Save full staging/publish receipt to `$HOME/Projects/expedition/scratch/SILIGOEDEL_HF_RELEASE_RECEIPT.md` (with live HF URL, commit SHA, `SHA256SUMS`, NVML/parity metrics, cost spent, and `sha256sum`).
   - Keep `PYTHONDONTWRITEBYTECODE=1`, `0` secrets, `<350K` context.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, live HF URL + commit SHA + parity/NVML + receipt path & SHA-256 + ready-for-blinded-audit flag) AND call `swarm_wait` in the same turn.

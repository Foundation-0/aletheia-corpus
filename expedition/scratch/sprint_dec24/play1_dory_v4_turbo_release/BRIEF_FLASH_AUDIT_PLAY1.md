# Brief: Independent Blinded Audit — Dory-2.0-4B SphereMap v4-Turbo Release Package

**CRITICAL VIBE TOOL RULE:** NEVER call `self.wait`; run synchronous bash commands only.

You are conducting a strict, independent, adversarial pre-publish audit (CPU-only, READ-ONLY — do NOT modify the staged release files, do NOT push to Hugging Face or GitHub) of the candidate release package for:
1. **Staged Hugging Face repository:** `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4/`
2. **Staged zero-weights GitHub package:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play1_dory_v4_turbo_release/github_engine_pkg/`
3. **Proposed GitHub PR body:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play1_dory_v4_turbo_release/PR_BODY.md`
4. **Primary evidence directory (for numerical cross-checking):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play1_dory_v4_turbo_release/evidence/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/`

## Write Your Verdict Report To
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play1_dory_v4_turbo_release/BLINDED_AUDIT_PLAY1.md`

## Mandatory 8-Gate Adversarial Audit Checklist
Execute EVERY check independently with `PYTHONDONTWRITEBYTECODE=1` and report exact command outcomes + any R1 (blocking), R2 (major), or R3 (minor) findings:

1. **Manifest Integrity & Weight Hygiene:**
   - Run `sha256sum -c SHA256SUMS` inside `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4/` and verify every single file (no missing, no extra untracked junk like `__pycache__` or `.pyc` or symlinks).
   - Run `sha256sum -c SHA256SUMS` inside `github_engine_pkg/` and verify **0** weight files (`.safetensors`, `.bin`, `.pt`, `.pth`, `.gguf`, `.npz`), **0** `__pycache__`/`.pyc`, **0** symlinks.
2. **HF Hub Contract & Upstream Licensing:**
   - Verify root `config.json` parses cleanly and includes valid `model_type` and `architectures` (so Hub download tracking activates).
   - Verify `generation_config.json`, tokenizer files, `LICENSE`, and `NOTICE_UPSTREAM_LICENSE.txt` accurately preserve upstream attribution/licensing with no contradictions.
3. **Leak, Secret, Host-Path & Internal-ID Scan:**
   - Grep BOTH trees + `PR_BODY.md` for `/home/`, `shahid`, secrets/tokens (`hf_`, `ghp_`, `sk-`, `AIza`), em dashes (`—`), and internal tracking IDs (`Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `GPU_STRIKE`, `LPI-`, `PLAY1`, `#45`). Any hit in public release files or `PR_BODY.md` is an **R1 blocker**!
4. **Prose Gate (`verify_apros_gate.py --dupes --strict`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on:
     - `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4/README.md`
     - `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4/FINDINGS.md` (if present)
     - `github_engine_pkg/README.md`
     - `PR_BODY.md`
   - Require `0` errors and `0` warnings on every file.
5. **Exact Numerical & Telemetry Cross-Check:**
   - Reconcile EVERY benchmark number (`tok/s`, `tok/J`, logit diff `0.0`, greedy parity `256/256` & `2,304/2,304`, peak VRAM, NVML power/energy, sample rate `100 Hz`, sample gap stats) claimed in HF `README.md`, `github_engine_pkg/README.md`, and `PR_BODY.md` directly against `verification_receipt.json`, `eval_nvml_receipt.json`, and primary `RESULTS.md` / JSON logs.
   - Verify `"energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED"` is present in the receipt JSON AND the exact uncontrolled-laptop energy disclaimer appears in the model card `README.md`.
   - Flag ANY unbacked number, overclaimed speedup, or mismatched precision as R1/R2.
6. **Code Security & R4 Parity Audit (CPU-Only):**
   - Inspect `build.sh`, `generate_v4_turbo.py`, CUDA `.cu` files, and Python modules in `github_engine_pkg/` and HF `v4_turbo/`: check for shell injection, hardcoded paths, silent fallback hiding a failed CUDA build or failed parity check, or bare `assert` statements in runtime library code.
   - Run the CPU-only test suite in `github_engine_pkg/` under ALL THREE Python flags (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, using `$HOME/.venvs/aletheia-gpu/bin/python3` if torch/numpy is imported, with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) — making sure NOT to leave any `__pycache__` behind in `github_engine_pkg/`!
7. **HF Publisher Dry-Run Gate:**
   - Independently execute `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh --dry-run --type model --repo ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4 --dir [REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4 --collection ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008 --collection ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768` (check exact flags in `publish_hf_artifact.sh --help` first if dual `--collection` syntax differs) and confirm **EXIT 0**.
8. **Final Verdict:**
   - Clearly state `VERDICT: PASS` (ONLY if `R1=0` and `R2=0`) or `VERDICT: FAIL` with exact file:line remediation steps for every finding.

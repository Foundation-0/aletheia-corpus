# Flagship 2 Upgrade Brief — SiliGemma-3.0 (`ahrazzle/SiliGemma-3.0` <-> `Moissanite-Labs/siligemma`)

- **Role & Profile:** Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` and `$HOME/.gemini/config/skills/aletheia-hf-publish/SKILL.md`.
- **HARD NO-CLAUDE RULE:** ZERO Claude usage anywhere.
- **Pre-Publish Blocker CLEARED:** `Track S204` (`$HOME/Projects/expedition/track-s204-gemma4-farkas/`) PASSED blinded 2-CLI R2 audit (`0H/0M/3L`, `AUDIT-S204-GEMMA4-FARKAS-R2.md`) and its verified `.slgb v4` artifact (`gemma4_e4b_s204_farkas.slgb`, `3,042,551,676 B`, `6cab2be2...`, `305,561,600` SECDED72 words, `118` `8.5 bpw` Farkas linears) is ALREADY on disk under `$HOME/hf-releases/siligemma-4-e4b-s204/` (`0.0 s` weight reuse!).
- **Primary Reference Docs (read targeted sections via `rg -n`):**
  - `$HOME/Projects/expedition/scratch/FLAGSHIP_NEXT_VERSION_BLUEPRINT.md` (Section 4 Universal Governance + Flagship 2 `SiliGemma-3.0`)
  - `$HOME/Projects/expedition/track-s193*` (22-kernel `E4B` `sm_86` engine) & `$HOME/Projects/expedition/track-s204-gemma4-farkas/` (`.slgb v4` Farkas)
  - `$HOME/Projects/expedition/scratch/SILQING_ISSUE4_NOTES.md` (`config.json` + `SHA256SUMS` + `trackDownloads: true` checklist)

## Hardware & `K-06` Single-Loader Serialization (MANDATORY)
- You are the SOLE active GPU0 worker (`RTX 3080 Laptop GPU`, `8 GiB` VRAM / `31 GiB` RAM).
- Wrap EVERY multi-GB GPU load/eval/benchmark via:
  ```bash
  time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
    "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B \
    "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1500 -- <cmd>
  ```
- Follow `1-Pass GPU` discipline: CPU selftest -> CPU `.slgb v4` header/CRC32/344-shape smoke -> tiny mock torch selftest -> `<30s` CUDA kernel microbench -> solo live RTX 3080 run (`<= 2` live GPU runs total!).
- Capture live `100 Hz` NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `gpu_temp_max_c`) with the mandatory uncontrollable-laptop-variables disclaimer in HF cards/receipts (and ZERO laptop `W`/`J/tok`/`Wh` claims in public GitHub `README.md`/PR bodies per `CLAIMS-RULING F(c)`!).
- Flush receipts pre-teardown, assert `torch.cuda.memory_allocated() == 0`, and confirm post-exit `nvidia-smi < 50 MiB`.

## Execution Scope (`Track S233` -> `ahrazzle/SiliGemma-3.0` + `Moissanite-Labs/siligemma`)
1. **Audit-Ready Track Directory:** Create `$HOME/Projects/expedition/track-s233-siligemma-v3/` (`WEIGHTS=0` inside `expedition/` — ALL binaries strictly under `$HOME/hf-releases/staging-siligemma-3.0/`!) containing:
   - Preregistered `PREREGISTRATION.json` (locked BEFORE live GPU eval!)
   - Bare-metal `sm_86` `.slgb v4` 2-tier (`4.5 bpw U-1` + `8.5 bpw Farkas`) zero-spill CUDA engine (`<= 48` regs, `0 B` spill, `0` `LDL`/`STL`) + SECDED/IRIS traps + kill-gated `H_16 ⊗ Had.16.3` (`d=256` sliding) + `H_32 ⊗ Had.16.3` (`d=512` full) `3bK/3bV` KV compression (`_SIGNS` memoized cleanly; only enable compressed KV in default runtime if it strictly beats BF16-KV kill-gates, otherwise keep opt-in flag & document honestly!).
   - **Fix `S204` Split-Drift Trap:** Evaluate matched `"\n"` `WT2` split + `top1` + `cosine >= 0.9995` CUDA-vs-Python `.slgb v4` parity + Passkey Needle + GSM8K / ARC-Easy + `B=1` & `B=16` throughput (`>= 72.0` / `>= 450.0 tok/s`) + `B=1 @ 128K` static arena (`<= 5,300 MiB` BF16-KV / `<= 3,500 MiB` compressed-KV, `0 B` dynamic alloc across `1,000` steps) + live `100 Hz` NVML telemetry!
   - Reject unverified/inapplicable ideas (`0-bpw k_bias` [`attention_bias: false` in Gemma-4], `V120`, `Paley`, `Delta=6`, `ZO-BOLT`).
   - Deterministic verifier `verify_s233_siligemma_v3.py` with structural ALLOWLIST exact-$\mathbb{Q}$ + global AST guard, strict JSON, `O_NOFOLLOW`, `>= 40` R5 must-fail probes, `6x -I --check` bit-identical, and honest `STAGE1_VERDICT.json` / `STAGE1_REPORT.md`.
2. **HF Release Staging (`$HOME/hf-releases/staging-siligemma-3.0/`):**
   - Stage complete `ahrazzle/SiliGemma-3.0` package (`license: apache-2.0` inherited from `google/gemma-4-E4B-it`, `license_link: https://ai.google.dev/gemma/docs/gemma_4_license`):
     - Exact upstream `google/gemma-4-E4B-it` root `config.json` (`silqing#4` — strictly verify `rope_theta`/context parity, zero config drift!) + `tokenizer*` + `gemma4_e4b_s204_farkas.slgb` (symlink or copy per `publish_hf_artifact.sh` — NOTE: `audit-check` / `hf` needs real regular file or hardlink, NEVER dangling symlink! Use `cp --reflink=auto` or `ln` hardlink to save disk space cleanly on btrfs!) + `LICENSE` + `NOTICE_UPSTREAM_LICENSE.txt` (fixing `siligemma#6`: `"Standard-Stack Release"`, NOT `"Companion Form A Drop-In Release"`!) + `siligemma_verification_receipt.json` + `SHA256SUMS` covering 100% of files + clean `README.md` (`hf download ahrazzle/SiliGemma-3.0 --local-dir ./SiliGemma-3.0`, NVML disclaimer, ZERO internal IDs!).
   - Run `$HOME/.gemini/config/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh --dry-run` against `$HOME/hf-releases/staging-siligemma-3.0/` and confirm **ALL gates PASS** (`GATE_ROOT_CONFIG`, `GATE_SHA256SUMS_COMPLETE`, `GATE_README_FETCH`, `GATE_INTERNAL_IDS`, `audit-check`).
   - **STOP BEFORE live `hf upload` and `git push`!** (Blinded 2-CLI audit runs first, and `Silqing-2.0` publishes BEFORE `SiliGemma-3.0`!)
   - Also write `SILIGEMMA_REPO_SYNC_NOTES.md` detailing exact changes for `Moissanite-Labs/siligemma` PR (`siligemma#6` fix + `.slgb v4` `sm_86` kernels + tracker `#1`).

## Exit Gates
- `WEIGHTS=0` in `expedition/`, `0` `__pycache__`, `nvidia-smi < 50 MiB`.
- `--cpu-selftest`, `--torch-selftest`, `6x -I --check` bit-identical, `aletheia audit-check` (never `-I`) PASS on `track-s233-siligemma-v3/` AND `publish_hf_artifact.sh --dry-run` PASS on `$HOME/hf-releases/staging-siligemma-3.0/`.
- Close with `post_message` (`<=8L`, `<=1500 B` `[done]`, key metrics + kill-gate verdicts + SHA-256s + `nvidia-smi` MiB) + `swarm_wait` in the same final turn.

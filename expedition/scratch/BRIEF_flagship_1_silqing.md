# Flagship 1 Upgrade Brief — Silqing (`ahrazzle/Silqing` + `ahrazzle/Silqing-2.0` <-> `Moissanite-Labs/silqing`)

- **Role & Profile:** Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` and `$HOME/.gemini/config/skills/aletheia-hf-publish/SKILL.md`.
- **HARD NO-CLAUDE RULE:** ZERO Claude usage anywhere.
- **Primary Reference Docs (read targeted sections via `rg -n`):**
  - `$HOME/Projects/expedition/scratch/FLAGSHIP_NEXT_VERSION_BLUEPRINT.md` (Section 4: Universal Governance Rules + Flagship 1 `Silqing`, plus Section 2 baseline)
  - `$HOME/Projects/expedition/scratch/SILQING_ISSUE4_NOTES.md` (`Moissanite-Labs/silqing#4` root `config.json` checklist)
  - Existing `Track S186b` / `Moissanite-Labs/silqing` (`main` & open `PR #2` `silqing-v2`, open `Issue #3` & `Issue #4`), `$HOME/hf-releases/Inkling-2-Mini-Siliquant-A16-H1/` (or `staging-silqing-1.0/`).

## Hardware & `K-06` Single-Loader Serialization (MANDATORY)
- You are the SOLE active GPU0 worker (`RTX 3080 Laptop GPU`, `8 GiB` VRAM / `31 GiB` RAM).
- Wrap EVERY multi-GB GPU load/build/eval/benchmark via:
  ```bash
  time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
    "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B \
    "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1200 -- <cmd>
  ```
- Follow `1-Pass GPU` discipline: CPU selftest -> tiny CPU/mock torch selftest -> `<30s` kernel microbench -> solo live RTX 3080 run (`<= 2` live GPU runs total!).
- Capture live `100 Hz` NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `gpu_temp_max_c`) with the mandatory uncontrollable-laptop-variables disclaimer in HF cards/receipts (and ZERO laptop `W`/`J/tok`/`Wh` claims in public GitHub `README.md`/PR bodies per `CLAIMS-RULING F(c)`!).
- Flush receipts pre-teardown, assert `torch.cuda.memory_allocated() == 0`, and confirm post-exit `nvidia-smi < 50 MiB`.

## Execution Scope (`Track S232` -> `ahrazzle/Silqing-2.0` + `Moissanite-Labs/silqing`)
1. **Audit-Ready Track Directory:** Create `$HOME/Projects/expedition/track-s232-silqing-v2/` (`WEIGHTS=0` inside `expedition/` — store ALL large binaries/weights strictly under `$HOME/hf-releases/staging-silqing-2.0/`!) containing:
   - Preregistered `PREREGISTRATION.json` (locked BEFORE live GPU eval!)
   - Exact upgraded CUDA/C11/Python implementation & deterministic offline/online verifier (`verify_s232_silqing_v2.py`) enforcing:
     1. **Full-128D `H_8 ⊗ Had.16.3` Quantized KV Ring** (from R2-verified `S223`/`S225`, replacing unsafe 1-pass KV compression)
     2. **`S216` AVX-512 / AVX2 Cold-Expert Kernel Hardening** (`16x16` AVX2 transpose, `u <= 128` fail-closed guard, Freivalds check)
     3. **`B=2 (pos=0..259)` FP32-Accum Split-KV Parity Cure** (closing V2.1's `1.055e-3 > 1e-3` drift cleanly to `<= 1.0e-3`!)
     4. **Reusing verified `.slqi` weights** (do NOT repack weights unless a quick kill-gated test strictly beats `.slqi` without regression; zero speculative waste!)
     5. **Zero-Spill `sm_86` SASS audit** (`0 B` stack/spill, `0` `LDL`/`STL`) and `0 B` dynamic decode allocation across `1,000` steps.
     6. **Strict offline `--check`** (`3x -I` bit-identical, structural ALLOWLIST exact-$\mathbb{Q}$ + global AST guard, strict JSON, `O_NOFOLLOW`, comprehensive R5 must-fail probes >= 40, binding the full benchmark table per `silqing#3`!).
   - Reject unverified/falsified ideas (`0-bpw k_bias` [0 text `k_bias` tensors], `V120`, `Paley`, `Delta=6`, `ZO-BOLT`, `ANNA`).
   - Run live RTX 3080 benchmarks & quality anchors (`WT2 K=3 T=2048`, Passkey Needle, ARC-Easy, `B=1`/`B=2`/`B=16` parity, static VRAM `<= 6.20 GiB`, `T=32K` KV fit, throughput, live NVML telemetry) and record honest verdicts in `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` (NEVER fabricate or inflate numbers — report honest kill-gate outcomes!).
2. **HF Release Staging (`$HOME/hf-releases/staging-silqing-2.0/`):**
   - Stage complete `ahrazzle/Silqing-2.0` package (`license: apache-2.0` inherited from `thinkingmachines/Inkling-2-Mini`):
     - Exact root `config.json` from `thinkingmachines/Inkling-2-Mini` (`silqing#4`!) + `tokenizer*` + `.slqi`/binaries + `silqing_verification_receipt.json` + `SHA256SUMS` covering 100% of files + clean `README.md` (`hf download ahrazzle/Silqing-2.0 --local-dir ./Silqing-2.0`, NVML disclaimer, ZERO internal IDs!).
   - Run `$HOME/.gemini/config/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh --dry-run` against `$HOME/hf-releases/staging-silqing-2.0/` and confirm **ALL gates PASS** (`GATE_ROOT_CONFIG`, `GATE_SHA256SUMS_COMPLETE`, `GATE_README_FETCH`, `GATE_INTERNAL_IDS`, `audit-check`).
   - **STOP BEFORE live `hf upload` and `git push`!** (Coordinator will trigger blinded 2-CLI non-Claude audit FIRST, then publish `ahrazzle/Silqing-2.0` + update HF collection + open/update `Moissanite-Labs/silqing` PR once `0H/0M` clears!).
3. **Also Stage Phase 1a Check:** Verify `$HOME/hf-releases/` has `config.json` synced for `ahrazzle/Silqing` (`8102497a`) and document exact diff needed to reconcile `Moissanite-Labs/silqing` (`main`, `PR #2`, `#3`, `#4`) in `$HOME/Projects/expedition/track-s232-silqing-v2/SILQING_REPO_SYNC_NOTES.md`.

## Exit Gates
- `WEIGHTS=0` in `expedition/`, `0` `__pycache__`, `nvidia-smi < 50 MiB`.
- `--cpu-selftest`, `--torch-selftest`, `6x -I --check` bit-identical, `aletheia audit-check` (never `-I`) PASS on `track-s232-silqing-v2/` AND `publish_hf_artifact.sh --dry-run` PASS on `$HOME/hf-releases/staging-silqing-2.0/`.
- Close with `post_message` (`<=8L`, `<=1500 B` `[done]`, key metrics + kill-gate verdicts + SHA-256s + `nvidia-smi` MiB) + `swarm_wait` in the same final turn.

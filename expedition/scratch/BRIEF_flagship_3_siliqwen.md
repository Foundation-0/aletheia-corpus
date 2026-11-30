# Worker Brief: `flagship-3-siliqwen` — Flagship `#3: SiliQwen-3.0` (`Track S234`, `ahrazzle/SiliQwen-3.0` $\leftrightarrow$ `Moissanite-Labs/siliqwen`)

## 0. Mandatory Profile, `K-06` Solo GPU0 & Strict Rules
- First read `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` (`L1..120`) AND `$HOME/.gemini/config/skills/aletheia-hf-publish/SKILL.md` (`L1..120`).
- **HARD NO-CLAUDE-ON-RL-OR-INFERENCE RULE:** Strictly ZERO Claude!
- **NO LIVE HF UPLOAD OR GIT PUSH YET** — dry-run staging ONLY (`publish_hf_artifact.sh --dry-run PASS`). Live upload happens strictly AFTER R2 `0H/0M` audit AND AFTER Flagships `#1` (`Silqing-2.0`) and `#2` (`SiliGemma-3.0`) are published!
- **You own solo GPU0 (`K-06`).** Wrap EVERY multi-GB PyTorch/HF/CUDA/bench execution inside:
  `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1200 -- ...`
- Keep context clean (`rg -n`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, ZERO `.pyc`, ZERO ELF binaries left after `make clean`, ZERO host-path leaks, ZERO weights in `$HOME/Projects/expedition/` — stage weights ONLY in `$HOME/hf-releases/staging-siliqwen-3.0/`!).

## 1. Scientific & Engineering Mission (Read Blueprint §4.3 + `Bartleby` Guard!)
Read:
- `$HOME/Projects/expedition/scratch/FLAGSHIP_NEXT_VERSION_BLUEPRINT.md` (specifically §4.3 `SiliQwen-3.0` & shared `silqing#4`/`SOP-13` requirements, `<=120L` slices),
- `$HOME/Projects/expedition/scratch/WAVE28_BARTLEBY_SHINMEGAMI.md` (the `Bartleby-Qwen3.5-9B` `rope_theta` / `max_position_embeddings` config-drift lesson & `_SIGNS` memoization pattern),
- Check existing local `SiliQwen-2.0` artifacts/code (`$HOME/hf-releases/`, `$HOME/Projects/expedition/track-s220*`, `track-s223*`, `track-s225*`, and `Moissanite-Labs/siliqwen` repo/issues including `#3`).

Build `$HOME/Projects/expedition/track-s234-siliqwen-v3/` implementing **Flagship `#3: SiliQwen-3.0`** cleanly with first-pass R2-ready engineering:
1. **Architecture & Verified Upgrade Stack (from Blueprint §4.3 + R2-PASS `S220`/`S223`/`S225`):**
   - Reuse/build the verified `SiliQwen` base `.slqw` artifact cleanly (check if an existing R2-verified `.slqw` checkpoint is already in `$HOME/hf-releases/` or local HF cache — reuse cleanly if exact bit-match, or pack cleanly without wasting VRAM/time!).
   - Integrate the R2-verified **`0-bpw k_bias` (exact zero-cost key-bias transport) + `H_8 ⊗ Had.16.3` `3b/3b` KV compression + optional `V720-64B` / zero-unpack WHT8 SM86 CUDA kernels** (`<=48` regs, `0 B` spill/stack, `0` LDL/STL verified via `cuobjdump`/`nvdisasm` SASS audit!).
   - **Bartleby Config-Drift Guard (`WAVE28`):** Programmatically assert **exact bit-for-bit parity** between `staging-siliqwen-3.0/config.json` and the upstream Qwen base `config.json` on ALL critical architecture fields (`rope_theta`, `max_position_embeddings`, `rope_scaling`, `hidden_size`, `num_hidden_layers`, `num_attention_heads`, `num_key_value_heads`, `vocab_size`, `tie_word_embeddings`, `rms_norm_eps`, `model_type`), rejecting any silent drift (`1e4` vs `1e7` RoPE or `32K` vs `262K` context)!
   - **Safety, Reliability & Security (First-Pass R2-Ready!):**
     - `silqing#4`: root `config.json` present & validated in `staging-siliqwen-3.0/` (plus `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `SHA256SUMS` covering 100% of files, `README.md` with ZERO internal IDs — NO `S234`/`S220`/`S223`/`S225`/`Track S*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#5xxx` in ANY filename, README, NOTICE, or receipt!).
     - Real C++17 ASan+UBSan `make test-cpu` harness (`-fsanitize=address,undefined -fno-sanitize-recover=all`, `stderr == ""`, exit 0 — NO empty `main(){return 0;}` stub!).
     - Safe file I/O (`O_RDONLY|O_NOFOLLOW|O_NONBLOCK`, overflow-safe bounds `b>limit||a>limit-b`, `pos<0||pos>=T_cap` pre-modulo, 64-bit NVML `KNOWN_THROTTLE_MASK`, `OOB` rejection, SECDED + live DED rollback + IRIS integrity check).
     - Matched symmetric `100 Hz` NVML measurement across ALL compared arms (`t_max_per_b` identical across arms, `unk=0`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer, ZERO laptop `W`/`J/tok`/`Wh` claims in `SILIQWEN_REPO_SYNC_NOTES.md` per `CLAIMS-RULING F(c)`!).
2. **1-Pass GPU Discipline (`profiles/probe.md`):**
   - Run `--cpu-selftest`, `make test-cpu` (ASan/UBSan), `make all` (`ZERO_SPILL_SASS_AUDIT_PASS=1`), and `<=2` mock `--torch-selftest` BEFORE loading any real model weights onto GPU0!
   - Run ONE clean live RTX 3080 `--run-live-gpu` evaluation measuring BF16 baseline vs `SiliQwen-3.0` (`BF16-KV` & `H_8 ⊗ Had.16.3` `3b/3b` KV with `0-bpw k_bias`): WikiText-2 NLL/PPL, GSM8K NLL, Passkey (`40/40`), ARC-E, CUDA vs PyTorch logit cosine/top-1 parity, long-context VRAM (`0 B` dynamic alloc, OOB pos rejection), matched `100 Hz` NVML `B=1` & `B=16` throughput, SECDED/DED/IRIS checks, and clean teardown (`memory_allocated()==0`, `nvidia-smi < 50 MiB`)!
   - Write `PREREGISTRATION.json`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `SILIQWEN_REPO_SYNC_NOTES.md` (addressing `Moissanite-Labs/siliqwen#3`, zero internal IDs, zero laptop power claims!).
3. **Strict Self-Verification & HF Dry-Run Staging:**
   - Structural AST hygiene & exactness checks + `>= 30` domain-valid R5 must-fail controls (ZERO synthetic self-throws!) + `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_s234_cpu.py` and `verify_s234_siliqwen_v3.py --check` (`_strict_json_eq(rederived, verdict)`).
   - Run `make clean` (ZERO ELF/`.pyc`/weights in `track-s234-siliqwen-v3/`) + `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s234-siliqwen-v3" --safety-scan --include-host-hygiene --strict-ancestors` (`PASS`).
   - Stage `$HOME/hf-releases/staging-siliqwen-3.0/` (clean public filenames, ZERO internal IDs!), verify `sha256sum -c SHA256SUMS` `100% OK`, and run `publish_hf_artifact.sh --dry-run` (`PASS`, NEVER upload!).
   - Verify `nvidia-smi < 50 MiB` (GPU0 FREE!).

## 2. Handoff
Close with `post_message` (`<=8L / <=1,500 B` `[done]` with honest kill-gate verdicts, quality/parity/VRAM/matched-NVML metrics, SASS `regs/spill`, `3x -I` + R5 + ASan/UBSan + `audit-check PASS`, `publish_hf_artifact.sh --dry-run PASS`, GPU0 MiB, and SHA-256s) + `swarm_wait` in the same final turn.

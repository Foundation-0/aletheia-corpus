# Worker Brief: `flagship-4-holosphere` — Flagship `#4: SiliSphere-2.0` (`Track S235`, `ahrazzle/SiliSphere-2.0` $\leftrightarrow$ `Moissanite-Labs/holosphere`)

## 0. Mandatory Profile, `K-06` Solo GPU0 & Strict Rules
- First read `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` (`L1..120`) AND `$HOME/.gemini/config/skills/aletheia-hf-publish/SKILL.md` (`L1..120`).
- **HARD NO-CLAUDE-ON-RL-OR-INFERENCE RULE:** Strictly ZERO Claude!
- **NO LIVE HF UPLOAD OR GIT PUSH YET** — dry-run staging ONLY (`publish_hf_artifact.sh --dry-run PASS`). Live upload happens strictly AFTER R2 `0H/0M` audit AND AFTER Flagships `#1`, `#2`, and `#3` are published!
- **You own solo GPU0 (`K-06`).** Wrap EVERY multi-GB PyTorch/HF/CUDA/bench execution inside:
  `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1800 -- ...`
- Keep context clean (`rg -n`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, ZERO `.pyc`, ZERO ELF binaries left after `make clean`, ZERO host-path leaks, ZERO weights in `$HOME/Projects/expedition/` — stage weights ONLY in `$HOME/hf-releases/staging-silisphere-2.0/`!).

## 1. Scientific & Engineering Mission (Read Blueprint §4.4!)
Read:
- `$HOME/Projects/expedition/scratch/FLAGSHIP_NEXT_VERSION_BLUEPRINT.md` (specifically §4.4 `SiliSphere-2.0` & shared `silqing#4`/`SOP-13` requirements, `<=120L` slices),
- Check existing `HoloSphere` / `SiliSphere` artifacts & verified tracks (`$HOME/hf-releases/`, `$HOME/Projects/expedition/track-s224*`, `track-s227*`, `track-s229*`, and `Moissanite-Labs/holosphere` issues `#5/#14/#20/#22` via read-only inspection!).

Build `$HOME/Projects/expedition/track-s235-silisphere-v2/` implementing **Flagship `#4: SiliSphere-2.0` (`HoloSphere-V6 15M`)** cleanly with first-pass R2-ready engineering:
1. **Architecture & Verified Upgrade Stack (from Blueprint §4.4):**
   - From-scratch **`HoloSphere-V6 15M`** trained/verified cleanly on our RTX 3080 (`Had.16.3` spherical QAT + `p_L q p_R` frequency-banded hybrid RoPE / Clifford transport + `MesaNet` / `2-DCA` + `Woodbury <= 2.5%` low-rank residual + `IMMA B=16` `sm_86` CUDA kernel, checking exact Blueprint §4.4 specs & existing verified components!).
   - Export packed `.slhs` checkpoint cleanly to `$HOME/hf-releases/staging-silisphere-2.0/` (clean public filename e.g. `silisphere_v2_15m.slhs`, ZERO internal IDs!).
   - Provide standalone verified inference/loader script (`run_silisphere2_inference.py --verify`) with `O_NOFOLLOW` / overflow-safe header & CRC-32 validation + exact logit parity vs PyTorch reference!
   - **First-Pass R2-Ready Hardening (learned from S232/S233/S234!):**
     - `silqing#4`: root `config.json` present & validated in `staging-silisphere-2.0/` (plus `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt` if any dataset/tokenizer attribution applies, `SHA256SUMS` covering 100% of files, `README.md` with ZERO internal IDs — NO `S235`/`S224`/`S227`/`S229`/`Track S*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#5xxx` in ANY filename, README, NOTICE, receipt, or sync notes!).
     - Real C++17 ASan+UBSan `make test-cpu` harness (`-fsanitize=address,undefined -fno-sanitize-recover=all`, `stderr == ""`, exit 0 — NO empty `main()` stub!).
     - `sm_86` SASS audit (`<=48` regs, `0 B` spill/stack, `0` LDL/STL), `0 B` dynamic alloc arena, `pos<0||pos>=T_cap` pre-modulo OOB rejection, SECDED/DED rollback, 64-bit `KNOWN_THROTTLE_MASK`.
     - Matched symmetric `100 Hz` NVML measurement across compared arms (`t_max_per_b` identical across arms, `unk=0`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer, ZERO laptop `W`/`J/tok`/`Wh` claims in `HOLOSPHERE_REPO_SYNC_NOTES.md` per `CLAIMS-RULING F(c)`!).
     - Complete receipt parity in `verify_staging_bundle`: deterministically build ALL expected receipt root keys + closed-keyset guard + hash ALL `SHA256SUMS` entries (`_strict_json_eq(expected_receipt, actual_receipt)`), with domain-valid R5 tamper tests!
2. **1-Pass GPU Discipline (`profiles/probe.md`):**
   - Run `--cpu-selftest`, `make test-cpu` (ASan/UBSan), `make all` (`ZERO_SPILL_SASS_AUDIT_PASS=1`), and a tiny mock `--torch-selftest` + wall-time scaling check (`<=0.75 * timeout`) BEFORE full live RTX 3080 QAT training + evaluation!
   - Run ONE clean live RTX 3080 `--run-live-gpu` run (training + held-out WikiText-2/val NLL/PPL + Passkey/long-context + CUDA vs PyTorch parity + matched `100 Hz` NVML `B=1`/`B=16` throughput + `.slhs` export + clean teardown `memory_allocated()==0`, `nvidia-smi < 50 MiB`)!
   - Write `PREREGISTRATION.json`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `HOLOSPHERE_REPO_SYNC_NOTES.md` (addressing `Moissanite-Labs/holosphere` `#5/#14/#20/#22`, zero internal IDs, zero laptop power claims!).
3. **Strict Self-Verification & HF Dry-Run Staging:**
   - Structural AST hygiene & exactness checks + `>= 35` domain-valid R5 must-fail controls + `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_s235_cpu.py`, `verify_s235_silisphere_v2.py --check`, and `--check-staging`.
   - Run `make clean` (ZERO ELF/`.pyc`/weights in `track-s235-silisphere-v2/`) + `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s235-silisphere-v2" --safety-scan --include-host-hygiene --strict-ancestors` (`PASS`).
   - Stage `$HOME/hf-releases/staging-silisphere-2.0/`, verify `sha256sum -c SHA256SUMS` `100% OK`, and run `publish_hf_artifact.sh --dry-run` (`PASS`, NEVER upload!).
   - Verify `nvidia-smi < 50 MiB` (GPU0 FREE!).

## 2. Handoff
Close with `post_message` (`<=8L / <=1,500 B` `[done]` with honest kill-gate verdicts, held-out quality/parity/VRAM/matched-NVML metrics, SASS `regs/spill`, `3x -I` + R5 + ASan/UBSan + `audit-check PASS`, `publish_hf_artifact.sh --dry-run PASS`, GPU0 MiB, and SHA-256s) + `swarm_wait` in the same final turn.

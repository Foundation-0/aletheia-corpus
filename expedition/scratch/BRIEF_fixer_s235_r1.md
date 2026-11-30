# Worker Brief: `fixer-s235-r1` — Close ALL `1H / 11M / 7L` R1 Audit Findings on Flagship `#4: SiliSphere-2.0` (`Track S235`)

## 0. Mandatory Profile, `K-06` Solo GPU0 & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (`L1..120`).
- **HARD NO-CLAUDE-ON-RL-OR-INFERENCE RULE:** Strictly ZERO Claude!
- **NO HF UPLOAD OR GIT PUSH YET** (dry-run only!).
- **You own solo GPU0 (`K-06`, currently `2 MiB / 8192 MiB` idle).** Wrap any CUDA/GPU/bench run inside:
  `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1200 -- ...`
- Keep reads bounded (`<=120L` slices, `rg -n`, `PYTHONDONTWRITEBYTECODE=1`, ZERO `.pyc`, ZERO ELF binaries left after `make clean`, ZERO host-path leaks).

## 1. Read & Close EVERY Finding in `AUDIT-S235-SILISPHERE-V2-R1.md`
Read `$HOME/Projects/expedition/verification/reports/AUDIT-S235-SILISPHERE-V2-R1.md` (`<=120L` slices) and close ALL **`1H + 11M + 7L`** cleanly and structurally:
1. **`H1` (Honest Law-4 Disclosure & Loader Strictness):**
   - Update `$HOME/hf-releases/staging-silisphere-2.0/README.md` (and `HOLOSPHERE_REPO_SYNC_NOTES.md`) so the headline & status section **explicitly and honestly disclose** the preregistered gate split (quality BPB `-0.2006`, Woodbury `2.41% <= 2.50%`, `B=16` `7.63x`, parity/SECDED/IRIS all PASS; single-batch throughput `2,652 vs 3,500 tok/s` and training peak VRAM `4.08 vs 3.50 GiB` did NOT meet the initial preregistered targets — ZERO internal `KG-HS6-*`/`S235` IDs in public README/sync notes!).
   - Fix `run_silisphere2_inference.py:145` so `--verify` fails closed on `status=FAIL` (or require explicit strict schema validation for partial-gate verified checkpoints cleanly, NEVER silently accepting `FAIL`!).
2. **`M1..M11` & `L1..L7` (Close EVERY Single One!):**
   - **SECDED (`arena.hpp:335`, `kernels:183`):** Fix `p_all==1 && syn7>71` (out-of-range 7-bit syndrome with odd parity MUST be classified as uncorrectable multi-bit error / DED rollback, NEVER SEC-healed!) and add explicit CPU+R5 test for `p_all==1 && syn7>71`!
   - **NVML `telemetry_complete` (`arena.hpp:848`):** Fail closed if `fn_thr_` lookup/call fails!
   - **`--check-staging` (`verify_s235_silisphere_v2.py:2647`):** Always re-derive and validate `STAGE1_VERDICT.json` (`_strict_json_eq`) inside `--check-staging` too!
   - **R5 controls (`verify:1074`):** Catch ONLY specific expected error types (NEVER bare `Exception`), add explicit R5 tests for every closed M finding!
   - **AST / inline assert / `RX_INTERNAL_IDS`:** Close unused AST/inline assert gap and tighten `RX_INTERNAL_IDS` so bare `S235`/`S224`/`S227`/`S229` (case-insensitive) is caught (`0` matches in `staging-silisphere-2.0/`!).
   - **Loader safety (`run_silisphere2_inference.py`):** Check `O_NOFOLLOW` segment-walk BEFORE `resolve()`, validate full `.slhs` header fields + bounds + CRC-32 cleanly!
   - **`config.json` & bench CLI:** Fix any `config.json` metadata/auto_map finding cleanly per R1 report and validate `--B` bounds in bench CLI!
   - Close all `7L` findings cleanly.
3. **Fast Live GPU0 Re-Attestation (NO Unnecessary 30-Min Retraining!):**
   - After editing `.cu`/`.hpp`, run `make clean && make all` (`ZERO_SPILL_SASS_AUDIT_PASS=1`, `<=40` regs, `0` spill/`LDL`/`STL`), `make test-cpu` (ASan+UBSan `stderr==""`, exit 0!).
   - Re-attest the updated CUDA binary live on solo RTX 3080 via `host_resource_guard.py` (reusing the ALREADY-TRAINED `silisphere_v2_15m.slhs` checkpoint if `--eval-only` / checkpoint-reuse mode is supported cleanly, OR running the fast bench/parity/SECDED/IRIS GPU re-attestation and syncing `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` + `staging-silisphere-2.0/` honestly so every SHA and live kernel measurement matches the updated `.cu`/`.hpp` bit-for-bit! Confirm `nvidia-smi < 50 MiB` afterward!).

## 2. Verification Gate
1. `make test-cpu` (ASan+UBSan PASS) + `make clean` (0 ELF/`.pyc`/weights left in `track-s235-silisphere-v2/`).
2. `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_s235_cpu.py`, `verify_s235_silisphere_v2.py --check`, and `--check-staging`.
3. `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s235-silisphere-v2" --safety-scan --include-host-hygiene --strict-ancestors` (`PASS`).
4. `cd "$HOME/hf-releases/staging-silisphere-2.0" && sha256sum -c SHA256SUMS` (`100% OK`), `run_silisphere2_inference.py --verify PASS`, `publish_hf_artifact.sh --dry-run PASS` (NEVER upload!), and `nvidia-smi < 50 MiB`.

## 3. Handoff
Close with `post_message` (`<=8L / <=1,500 B` `[done]` confirming `1H + 11M + 7L` closed, SASS/ASan/GPU re-attestation, `3x -I`, `audit-check PASS`, `publish_hf_artifact.sh --dry-run PASS`, GPU0 MiB, and updated SHAs) + `swarm_wait` in the same final turn.

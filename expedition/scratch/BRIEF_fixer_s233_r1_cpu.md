# Worker Brief: `fixer-s233-r1-cpu` — Close `0H / 1M / 7L` R1 Audit Findings on Flagship `#2: SiliGemma-3.0` (`Track S233`)

## 0. Mandatory Profile & Strict Boundaries
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (`L1..120`).
- **STRICTLY CPU-ONLY (ZERO GPU! Another worker owns GPU0 right now — NEVER touch CUDA execution or PyTorch GPU!).**
- **STRICTLY ZERO CLAUDE, NO HF UPLOAD/PUSH YET** (dry-run only!).
- Keep reads bounded (`<=120L` slices, `rg -n`, `PYTHONDONTWRITEBYTECODE=1`, ZERO `.pyc`, ZERO ELF binaries left after `make clean`, ZERO host-path leaks).

## 1. Read & Close EVERY Finding in `AUDIT-S233-SILIGEMMA-V3-R1.md`
Read `$HOME/Projects/expedition/verification/reports/AUDIT-S233-SILIGEMMA-V3-R1.md` (`<=120L` slices) and close ALL **`1M + 7L`** cleanly:
1. **`M1` (`Makefile:78-81` `test-cpu` ASan/UBSan):** Replace the empty `main(){return 0;}` stub with a real C++17 ASan+UBSan (`-fsanitize=address,undefined -fno-sanitize-recover=all`, `ASAN_OPTIONS=detect_leaks=1:halt_on_error=1`, `UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1`) harness that compiles and exercises the REAL `siligemma_v3_arena.hpp` / CPU selftest logic (`stderr == ""`, exit 0)!
2. **All `7L` findings (`L1..L7`):** Close every single Low finding cleanly:
   - Fix `arena.hpp` `KNOWN_THROTTLE_MASK` (64-bit NVML throttle mask!),
   - **CRITICAL PUBLIC HF HYGIENE (`staging-siligemma-3.0/`):** Rename `gemma4_e4b_s204_farkas.slgb` $\to$ `gemma4_e4b_farkas_v4.slgb` (zero internal `s204`/`S204`/`S233`/`S200` IDs anywhere in filenames, `README.md`, `NOTICE_UPSTREAM_LICENSE.txt`, `config.json`, receipts, or `SHA256SUMS`!), add the full `3b/3b` parity metrics to `staging-siligemma-3.0/README.md`, fix `NOTICE_UPSTREAM_LICENSE.txt:9` label, regenerate `SHA256SUMS`, verify `sha256sum -c SHA256SUMS` `100%` OK, and run `publish_hf_artifact.sh --dry-run PASS`!
   - Fix `STAGE1_VERDICT.json` `files_scanned` (`7` vs `10`) and any `verify_s233_siligemma_v3.py` `--check` parity items!
   - **IMPORTANT CHECK ON `siligemma_v3_bench_sm86.cu`:** Check whether `STAGE1_VERDICT.json` / `--check` hashes `siligemma_v3_bench_sm86.cu` against the live GPU receipt!
     - If you edit `siligemma_v3_bench_sm86.cu` or `siligemma_v3_arena.hpp` and `--check` requires a fresh live GPU run to re-attest the binary/source SHA-256, DO NOT fudge or weaken `--check`! Instead: compile-verify `make all` + `test-cpu` ASan/UBSan + `nvcc` syntax/SASS check cleanly on CPU (`make clean` afterward), verify `test_s233_cpu.py` + `aletheia audit-check PASS`, and explicitly report `GPU_RERUN_NEEDED=yes` (or `GPU_RERUN_NEEDED=no` if `--check` + `3x -I` already pass honestly without touching live GPU receipts!).

## 2. Verification Gate (CPU-Only)
1. Run `make test-cpu` (real ASan/UBSan `stderr==""` PASS!) + `make clean` (zero ELF binaries left!).
2. Run `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_s233_cpu.py` and `verify_s233_siligemma_v3.py --check` (if `GPU_RERUN_NEEDED=no`, `--check` must pass bit-identically across `3x -I`; if `GPU_RERUN_NEEDED=yes`, report exact reason clearly!).
3. Verify `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s233-siligemma-v3" --safety-scan --include-host-hygiene --strict-ancestors` `PASS` (`0` weights, `0` `.pyc`, `0` ELF, `0` leaks).
4. Run `bash "$HOME/.gemini/config/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh" --repo-id ahrazzle/SiliGemma-3.0 --staging-dir "$HOME/hf-releases/staging-siligemma-3.0" --repo-type model --dry-run` (`PASS`! Check exact script flags via `--help` first; NEVER upload!).

## 3. Handoff
Close with `post_message` (`<=8L / <=1,500 B` `[done]` with `M1 + L1..L7` status, `GPU_RERUN_NEEDED=yes/no`, ASan/UBSan result, `audit-check PASS`, `publish_hf_artifact.sh --dry-run PASS`, and updated SHA-256s) + `swarm_wait` in the same final turn.

# Worker Brief: `fixer-s234-r1-cpu` — Close ALL `2C / 1H / 4M / 6L` R1 Audit Findings on Flagship `#3: SiliQwen-3.0` (`Track S234`)

## 0. Mandatory Profile & Strict Boundaries
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (`L1..120`).
- **STRICTLY CPU-ONLY (ZERO GPU! Another worker owns GPU0 right now — NEVER run CUDA/GPU code!).**
- **STRICTLY ZERO CLAUDE, NO HF UPLOAD/GIT PUSH YET** (dry-run only!).
- Keep reads bounded (`<=120L` slices, `rg -n`, `PYTHONDONTWRITEBYTECODE=1`, ZERO `.pyc`, ZERO ELF binaries left after `make clean`, ZERO host-path leaks).

## 1. Read & Close EVERY Finding in `AUDIT-S234-SILIQWEN-V3-R1.md`
Read `$HOME/Projects/expedition/verification/reports/AUDIT-S234-SILIQWEN-V3-R1.md` (`<=120L` slices) and close ALL **`2C + 1H + 4M + 6L`** completely:
1. **`S234-R1-C1` + `S234-R1-C2` + `S234-R1-H1` (`staging-siliqwen-3.0/run_siliqwen3_inference.py`):**
   - Fix `C1` (`U-1` nibble `^8` exact parity with CUDA/C++ `.slqw` format!),
   - Fix `C2` (`<10I6Q` exact layer struct unpacking instead of `<22I`!),
   - Fix `H1` (`_rad` exact `128x1b` `splitmix64` matching the C++/CUDA kernel bit-for-bit!).
   - **MANDATORY CPU PARITY TEST:** Add an explicit real CPU test in `test_s234_cpu.py` that parses a real/synthetic `.slqw` layer header (`<10I6Q`) and verifies `run_siliqwen3_inference.py`'s `_rad` + `U-1` (`^8`) dequant matches the C++ reference implementation bit-for-bit (and add R5 tamper tests proving corrupt nibble/header fails)!
2. **`S234-R1-M1..M4`:**
   - `M1`: Scrub ALL internal IDs (`aletheia.s234.*` -> clean public schema name, plus grep ALL text/JSON/MD/PY files in `staging-siliqwen-3.0/` for `s[0-9]{2,3}|p[0-9]{2,3}|exp[-_]q|kg[-_]|sop[-_]|cs[-_]|audit[-_]|track[-_ ]s` -> MUST return `0` matches! Fix `rx_internal` blind spot and add R5 test!).
   - `M2`: Fix `c_v720_cb` OOB bounds (`w16 < 720` explicit bounds check / reject or clamp strictly to `<720`, NEVER `w16 & 0x3FF` into `720..1023`!).
   - `M3`: Fix `telemetry_complete` so `fn_thr_` failure sets `telemetry_complete = false` fail-closed!
   - `M4`: Fix `run_check` so missing/tampered staging bundle NEVER skips silently — fail closed with explicit error, verify ALL `SHA256SUMS` entries + complete closed-keyset receipt parity (`_strict_json_eq(expected_receipt, actual_receipt)`), and add R5 tamper tests!
3. **`L1..L6`:** Close ALL `6` Low findings cleanly.
4. Check honestly whether editing `.cu`/`.hpp` for `M2`/`M3` requires a brief 1-pass solo GPU re-attestation once GPU0 frees up (report `GPU_RERUN_NEEDED=yes` or `no` honestly without weakening `--check`!).

## 2. Verification Gate (CPU-Only)
1. Run `make test-cpu` (ASan+UBSan `stderr == ""`, exit 0!) + `make all` (verify `ZERO_SPILL_SASS_AUDIT_PASS=1`, `<=48` regs, `0` spill/`LDL`/`STL`) + `make clean` (ZERO ELF binaries left!).
2. Run `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_s234_cpu.py` and `verify_s234_siliqwen_v3.py --check`.
3. Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s234-siliqwen-v3" --safety-scan --include-host-hygiene --strict-ancestors` (`PASS`).
4. Re-sync `$HOME/hf-releases/staging-siliqwen-3.0/` (`SHA256SUMS`, `sha256sum -c SHA256SUMS` `100% OK`, `run_siliqwen3_inference.py --verify PASS`, `publish_hf_artifact.sh --dry-run PASS`, NEVER upload!).

## 3. Handoff
Close with `post_message` (`<=8L / <=1,500 B` `[done]` confirming `2C + 1H + 4M + 6L` closed, `GPU_RERUN_NEEDED=yes/no`, `3x -I`, ASan/UBSan, SASS, `audit-check PASS`, `publish_hf_artifact.sh --dry-run PASS`, and updated SHAs) + `swarm_wait` in the same final turn.

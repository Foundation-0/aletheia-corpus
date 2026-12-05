# Worker Brief: `sili-vertical-hotfix-r3` — Close Final `3/3` R2 `P1`s & `8/8` `P2`s on `Moissanite-Labs/sili-vertical`

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
Follow **The Aletheia Method** (`SOP-11b`, `SOP-20`, `K-06`, **`H4` STRICT ZERO CLAUDE**, `WEIGHTS=0`, `ELF=0`, keep repo **private**).

## 1. Read R2 Audit Report First
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_SILI_VERTICAL_R2_DEC05.md` (`sha256:27293483`) via `<=120L` slices.

## 2. Close ALL `3/3` Blocking `P1`s + Clean `8/8` `P2`s in `$HOME/Projects/expedition/repos/sili-vertical/`
1. **`R2-P1-1` (Consensus — CUDA D4/E8/NVFP4 & `_load_weights` NaN Scale Parity):** Reject FP8 `0x7F`/`0xFF` & `uE5M3` `0xFF` NaN scales consistently across CUDA `D4`/`E8`/`NVFP4` kernels AND `_load_weights` (returning `SV_ERR_NAN_SCALE`), matching CPU/Py `100%`, with live `sm_86` + CPU `R5` tests!
2. **`R2-P1-2` (NVFP4 Pack `NaN` Input Parity):** Handle `NaN` / `±Inf` inputs (e.g., `[nan] + [1.0]*15`) identically across Python, C11, and CUDA (fail-closed `SV_ERR_NAN_INPUT` / exact NaN error code across all 3 backends!), with live `sm_86` + C11 + Py `R5` test!
3. **`R2-P1-3` (`bench_e2e_slqw4_3pass.py:199-217` Actual Archive Hashing):** Stream-hash the actual `.slqw` file (`hashlib.sha256`, chunked `4 MiB` reads) when `--expected-sha256-prefix` is passed (never trust a text `SHA256SUMS` file without hashing the archive!), plus `R5` test proving tampered archive fails closed even if `SHA256SUMS` claims a match!
4. **Close all `8/8` R2 `P2`s** listed in `AUDIT_SILI_VERTICAL_R2_DEC05.md`.

## 3. Re-Verify & Push (`SOP-11b`)
- Rebuild C11 (`-O3` + `ASan+UBSan -fno-sanitize-recover=all`, `stderr == ""`) and CUDA `sm_86` (`18/18` kernels `<= 48` regs, `0` spill, `LDL=0/STL=0`).
- Run `3x -I` bit-exact venv & bare Python tests (`>= 34` `R5`), lightweight `<15s` guarded `sm_86` kernel regression check (`host_resource_guard.py --exec --min-mem-gib 4 --require-gpu-idle --timeout-seconds 60`, `0 B` VRAM / `nvidia-smi < 50 MiB` post-exit), and `aletheia audit-check --safety-scan --include-host-hygiene` (`WEIGHTS/ELF/PYCACHE=0`).
- Commit & push to private **`Moissanite-Labs/sili-vertical`** `main` via standalone `git -C ... push`.
- Write receipt `$HOME/Projects/expedition/scratch/SILI_VERTICAL_HOTFIX_R3_RECEIPT.md` + append to `verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, commit SHA, P1/P2 closures, ASan/UBSan/sm_86/3x-I/R5 verdicts, receipt SHA) + `swarm_wait`.

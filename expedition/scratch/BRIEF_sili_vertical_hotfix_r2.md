# Worker Brief: `sili-vertical-hotfix-r2` — Close All `5/5` R1 `P1`s & Clean `P2`s on `Moissanite-Labs/sili-vertical`

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
Follow **The Aletheia Method** (`SOP-11b`, `SOP-20`, `K-06`, **`H4` STRICT ZERO CLAUDE**, `WEIGHTS=0`, `ELF=0`, keep repo **private**).

## 1. Read R1 Audit Report First
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_SILI_VERTICAL_R1_DEC05.md` (`sha256:0f587669`) and `scratch/BLIND_AUDIT_SILI_VERTICAL_R1_CRITIQUES.md` (`6b3154cf`) via `<=120L` slices.

## 2. Close ALL `5/5` Blocking `P1`s + Clean `P2`s in `$HOME/Projects/expedition/repos/sili-vertical/`
1. **`P1-1` (CUDA MXFP8 `0xFF` UE8M0 NaN Propagation):** In `quant_kernels.cu` (`:95, 1268-1314, 1923-1942`), detect `0xFF` UE8M0 scales deterministically (device error flag / atomic error code) and return **`SV_ERR_NAN_SCALE`** matching CPU behavior, with explicit `R5` CUDA+CPU test!
2. **`P1-2` (`sv_nvfp4_pack_cpu` Byte Parity):** In `quant_kernels.c` (`:583, 588`), replace `val * (1.0f / sc)` with exact division `val / sc` matching Py/CUDA bit-for-bit, and add explicit `R5` regression test on `[9.75, 2.84375, ...]` verifying `0` byte mismatch!
3. **`P1-3` (`k_nvfp4_pack_dev` Half-Warp Early Exit UB):** In `quant_kernels.cu` (`:1631, 1638, 1674`), guard memory access cleanly without early-returning half a warp before `__shfl_*_sync(0xFFFFFFFFU)` (or use active mask / full-warp uniform loop!), keeping `<= 48` regs, `0` spill (`LDL=0/STL=0`), AND add explicit `R5` CUDA regression test for **odd `total_blks`** (e.g. `1, 3, 17, 33`)!
4. **`P1-4` (Unchecked Manifest `nbytes` / `V == vocab_size` / `hot_orders`):** In `slqw4_native_runtime.py` (`:370-385, 419, 469-472, 513-530, 732-746`), add strict fail-closed validation of `nbytes` bounds, `V == vocab_size`, and `hot_orders` permutation/range checks, plus explicit `R5` malformed-manifest negative controls!
5. **`P1-5` (Center-2 Live Thermal Pacing):** In `slqw4_native_runtime.py` (`:1369-1386, 1440`), wire `A3_SomaticCenter2` live NVML thermal/throttle telemetry directly into the decode loop's speculative prefetch / loop pacing with explicit unit + `R5` test verifying smooth throttling under synthetic thermal/power throttle masks (`0x404`/`0x448`) with `0` chatter!
6. **Close clean `P2`s (`14` listed in `AUDIT_SILI_VERTICAL_R1_DEC05.md`)** without breaking parity or `<=48` regs!

## 3. Re-Verify & Push (`SOP-11b`)
- Rebuild C11 (`-O3` + `ASan+UBSan -fno-sanitize-recover=all`, verify `stderr == ""`) and CUDA `sm_86` (`--ptxas-options=-v`, verify ALL kernels `<= 48` regs, `0` spill, `LDL/STL=0`).
- Run `3x -I` bit-exact Python/C11 tests + lightweight `<15s` CUDA kernel regression test (guarded by `host_resource_guard.py --exec --min-mem-gib 4 --require-gpu-idle --timeout-seconds 60`, verifying `P1-1`/`P1-2`/`P1-3` on live `sm_86` + `0 B` teardown — no need to reload the `14.67 GiB` archive unless needed; note exact scope honestly!).
- Run `aletheia audit-check --safety-scan --include-host-hygiene` across ALL tracked files (`WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `0` leaks/host paths/internal IDs).
- Commit & push to private **`Moissanite-Labs/sili-vertical`** `main` via standalone `git -C ... push` command.
- Write receipt `$HOME/Projects/expedition/scratch/SILI_VERTICAL_HOTFIX_R2_RECEIPT.md` + append to `verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, new commit SHA, P1/P2 closure tally, ASan/UBSan/sm_86/3x-I/R5 verdicts, receipt SHA) + `swarm_wait`.

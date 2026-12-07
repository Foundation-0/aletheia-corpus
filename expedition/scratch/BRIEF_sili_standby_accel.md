# Assignment: SOP-12 Auto-Dispatch — Always-On K-06 Local Standby Worker + Whole-Stack Native C11/CUDA Acceleration

## Two PI Insights Captured & Auto-Dispatched (`SOP-12 / CS-33`)
1. **Always-On Preemptible `$0` Infinite-Token Local Team Worker (`SiliQwen-4` + `Inkling-2-Mini`/`SiliGoedel-V3`):**
   - When the local RTX 3080 8 GiB is NOT busy with GPU experiments (`K-06` `heavy_model_loader.lock` idle), run `sili-vertical` (`11.95 tok/s`, `6.99 GiB` VRAM / `2.23 GiB` RAM) as a localhost-only standby worker daemon to absorb high-volume `$0` swarm tasks (triage, hygiene/diff pre-screen, JSON/card extraction, Lean tactic drafts, local non-Claude council pre-screen).
2. **Broad Whole-Stack Pure-Python -> Native C11/AVX2 + Zero-Spill `sm_86` CUDA Acceleration:**
   - Apply the exact `sili-vertical` zero-spill engineering pattern (`<=48` regs, `LDL/STL=0`, ASan+UBSan clean, exact parity) across Pure-Python bottlenecks in our stack (and external reusable targets).

## Required Execution Steps (Laws 1-5, SOP-7/12/20/22b)
1. **SOP-12 Preregistration & Queue Capture (Falsifiable Controls + Kill Gates):**
   - Write a timestamped Preregistration Amendment with explicit falsifiable hypotheses, matched baselines, and kill gates to `$HOME/Projects/expedition/scratch/PREREG_STANDBY_AND_NATIVE_ACCEL_DEC05.md` (`sha256sum` recorded).
   - Append concise entries cleanly (using `flock` on a tiny lockfile or atomic append at EOF; read only last 20 lines first) to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` and `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
2. **Track A — Preemptible `K-06`-Safe Local Standby Worker (`sili_standby_worker.py`):**
   - Design and implement a clean, self-tested prototype in `$HOME/Projects/expedition/scratch/sili_standby_accel/sili_standby_worker.py` (localhost `127.0.0.1` ONLY, 0 non-loopback bind, 0 secrets):
     - OpenAI-compatible `/v1/chat/completions`, `/v1/models`, `/health`, `/yield` HTTP API wrapping `Moissanite-Labs/sili-vertical` (pluggable backend so `SiliQwen-4`, `SiliGoedel-V3`, or `Inkling-2-Mini` if open weights exist can swap cleanly).
     - **Hard `K-06` Cooperative Preemption:** watches `$HOME/.cache/aletheia/heavy_model_loader.lock` (or `host_resource_guard.py` lock path — verify exact lock path in `scripts/host_resource_guard.py`!) + `SIGUSR1` + `/yield` to drop VRAM to `<50 MiB` within `<1s` whenever any GPU experiment runs, refusing inference (`503 GPU_YIELDED`) until lock is free.
     - **Center-2 Laptop Thermal & Acoustic Guard:** event-driven load-on-demand, idle auto-unload (`idle_ttl_s=120`), NVML temperature ceiling (`<=76 C`) & power cap awareness so the laptop doesn't burn `70 W` while idle.
     - Verify `--cpu-selftest` (`3x -I` bit-exact, `>=8` real `R5` negative controls: non-loopback rejected, `K-06` lock triggers instant yield + `503`, idle TTL triggers unload, thermal trip triggers throttle/unload, `audit-check PASS`).
     - Specify the empirical **Local-Worker Quality Gate** (honest Law-4 triage: what tasks `SiliQwen-4` handles at `>=70%` frontier parity for `$0` vs what stays on cloud frontier).
3. **Track B — Whole-Stack Native Speedup Map + TWO Live Verified Native Kernels (`Py` vs `C11 AVX2` vs `CUDA sm_86`):**
   - Audit our Pure-Python stack hotspots across all 7 pillars (`braid_matcher.py` 3-way/4-way hypergraph braiding over `14,129` corpus artifacts, `DetReduce-127b` deterministic contraction for `S102`/`HALO`/`Kindelia`, `aletheia` corpus/AST/safety scanner, `wc-opti` `ZoneAirlockGate`/`OrthTriad`, `math0`/`SiliQuant` lattice covering/SVP search, `OptiFab` `h>=4` Kerr ODE/transfer sweep) and rank by **Speedup x Leverage x Transferability**.
   - **Build, compile, verify, and benchmark LIVE (in `$HOME/Projects/expedition/scratch/sili_standby_accel/`) TWO high-leverage zero-spill kernels RIGHT NOW:**
     1. **`detreduce127` (`detreduce127.c` AVX2 `__int128` + `detreduce127.cu` `sm_86` PTX `add.cc`/`addc` exact 127-bit deterministic reduction):**
        - Must pass `ASan+UBSan stderr == ""`, `ptxas <= 48` regs, `0` spill, `LDL/STL = 0`, **exact bit-for-bit parity** against Python `int` (and show `0` cross-order drift vs IEEE float64 drift!), plus `>=6` `R5` negative controls (overflow/null/misaligned/zero-len/bad-stride).
     2. **`braid_hypergraph` (`braid_hypergraph.c` AVX2 + `braid_hypergraph.cu` `sm_86` bitmask 3-way `LOCK x KEY` + firewall-exclusion matcher):**
        - Exact parity against `tools/braid_matcher.py` on real `cartography/operator_cards.json` (`59+` cards), PLUS synthetic scaling benchmark at `N=256`, `N=1,024`, `N=4,096` cards (`Py` vs `C11 AVX2` vs `sm_86` `<=48` regs `LDL/STL=0`) proving sub-second whole-corpus emergent triple-braiding!
   - **GPU Safety (`K-06`):** Wrap ONLY the short `<20s` CUDA micro-benchmarks with `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 4 --require-gpu-idle --timeout-seconds 60 -- <cmd>` (no multi-GB PyTorch loads!). Verify `nvidia-smi < 50 MiB` after completion.
4. **Report & Clean Handoff:**
   - Save full report + verified speedup tables + SHA-256 receipts to `$HOME/Projects/expedition/scratch/SILI_STANDBY_AND_NATIVE_ACCEL_REPORT.md`.
   - Keep `PYTHONDONTWRITEBYTECODE=1`, `0` secrets, `0` host-path leaks, `<350K` context (`<=120L` slices).
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, report path + SHA-256 + `detreduce127` & `braid_hypergraph` exact `Py`/`C11`/`sm_86` speedups + `sili_standby_worker` selftest verdict) AND call `swarm_wait` in the same turn.

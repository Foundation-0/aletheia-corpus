# Assignment: Track 2B v5 Universal Adapters (`A1..A4`) & Verified HF Jobs Packer (`$0` Build/Verify Pass)

## Context & Inputs
- Track 2B Plan (verified `#6530`): `$HOME/Projects/expedition/scratch/TRACK2B_CONVERGED_V2_PLAN.md` (`sha256: a100fb5657...`) and `$HOME/Projects/expedition/scratch/track2b_v2/`.
- Base repo: `$HOME/Projects/expedition/repos/sili-vertical` (`main @ d092a47bb4f4`, `[BLINDED PASS]`).
- **DO NOT modify `main` in-place** (other workers read `repos/sili-vertical` on `main`). Create an isolated git worktree:
  `git -C $HOME/Projects/expedition/repos/sili-vertical worktree add -b feat/track2b-v5-adapters "$HOME/.cache/aletheia-wt/sili-vertical-v5" main`
  and do ALL edits, builds, tests, and pushes inside `$HOME/.cache/aletheia-wt/sili-vertical-v5` (clean up or keep clean on completion with `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`!).

## Required Execution Steps (`$0` Build & Verification — DO NOT launch paid HF Jobs in this worker!)
1. **Implement Backward-Compatible `.slqw v5` + 4 Minimal Adapters (`<=320` LoC target across C11/CUDA/Py):**
   - Preserve `100%` backward compatibility with `.slqw v4` (`32 B` trailer) and all existing `18/18` `sm_86` kernels (`<=48` regs, `LDL/STL=0`, `0` stack/spill, `ASan+UBSan stderr == ""`).
   - Implement the 4 adapters defined in `TRACK2B_CONVERGED_V2_PLAN.md`:
     - **`A1`**: GeGLU / ReLU^2 / ClampedSwiGLU / logit softcap
     - **`A2`**: Mamba-2 SSM block (`Nemotron-3.5-30B`)
     - **`A3`**: Sliding-Window Attention (SWA) / `k_eq_v` / NoPE / `k_bias` + attention sink (`Gemma-4-31B`, `gpt-oss-20b`)
     - **`A4`**: `D4*` `1.5625 bpw` ultra-compact pack/dequant/GEMV
   - Enforce ALL `6/6` `SOP-22b` honest-kill guardrails (ban QSI-MoE, Cataglyphis 5-design basis mismatch, JerkBrake LR starvation, etc.) and strict finite-input / NaN-scale (`-17`/`-18`) / `O_NOFOLLOW` / bounds guards matching `sili-vertical` R3 standards!
2. **Wire Production-Ready `--live-pack` HF Jobs Runner (`scratch/track2b_v2/` + `sili-vertical` branch):**
   - Upgrade the dry-smoke HF Jobs packer from `scratch/track2b_v2/` so `--live-pack` is real, non-stub, fail-closed, respects per-family hard budget caps (Core-8F total `<= $36`, Full-10 `<= $46 <= $60` cap), emits exact `SHA256SUMS` + NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + disclaimer) + 0 internal IDs (`SOP-13`), and enforces automatic teardown on completion/error.
   - Verify `--dry-run` on ALL `8` core + `2` optional families (`RC=0`, `$0` spent) and mocked unit tests covering `--live-pack` argv/env/budget-cap/teardown without spending a cent!
3. **Full Verification Suite (`$0` Host CPU + Short `<20s` CUDA Kernel Parity Only):**
   - `ASan+UBSan` (`-fno-sanitize-recover=all`, `stderr == ""`) on C11 tests.
   - `nvcc -arch=sm_86 --ptxas-options=-v` + `cuobjdump --dump-sass`: verify ALL kernels (original `18` + new `A1..A4` kernels) stay `<= 48` registers, `0` spill, `LDL/STL = 0`!
   - Wrap ONLY short `<20s` CUDA micro-parity tests in `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 4 --require-gpu-idle --timeout-seconds 60 -- <cmd>` (no multi-GB model loads; confirm `nvidia-smi < 50 MiB` post-run).
   - `3x -I` bit-exact determinism on bare Python & venv, `>=25` genuine `R5` negative controls (including all `A1..A4` edge/NaN/overflow cases + `6/6` `SOP-22b` bans), `audit-check --safety-scan PASS` (`0` secrets, `0` host paths, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`).
4. **Push Feature Branch & Clean Handoff:**
   - Commit cleanly on `feat/track2b-v5-adapters` and push to private `origin` (`Moissanite-Labs/sili-vertical`, keeping `main @ d092a47` untouched!).
   - Remove the temporary worktree cleanly after verifying remote SHA (`git -C $HOME/Projects/expedition/repos/sili-vertical worktree remove "$HOME/.cache/aletheia-wt/sili-vertical-v5"`).
   - Write full receipt to `$HOME/Projects/expedition/scratch/TRACK2B_V5_BUILD_RECEIPT.md` (with commit SHA, kernel register/SASS table, `3x -I` SHA, `R5` count, and ready-for-pre-spend-audit status).
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, branch+commit SHA, kernel count + max regs + `LDL/STL=0`, `R5` count, receipt path + SHA-256) AND call `swarm_wait` in the same turn.

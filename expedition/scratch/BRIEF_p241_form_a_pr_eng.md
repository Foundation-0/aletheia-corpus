# Worker Brief: `p241-form-a-pr-eng` — Build & Verify Two-Way Symbiotic Form-A Package (`EXP-Q95b` Outbound for `jasontitus/loopedqwen` + `EXP-Q95` Inbound Prep for `Moissanite-Labs/sililoop`)

## Mission & Strict Constraints (`SOP-11` / `SOP-14` / `SOP-20`)
- **CPU-ONLY PURE-PYTHON / PURE-PYTORCH ENGINEERING (TINY MOCK TENSORS ONLY — ZERO MULTI-GB MODEL WEIGHTS, ZERO GPU, ZERO CLAUDE!).**
- **NEVER touch GPU (`CUDA_VISIBLE_DEVICES=""`), `epistemic_rag.sqlite`, or `track-s193*`/`s194*`/`s196*`/`s198*`** (`s193-r2-fix-gpu` holds the GPU lock!). Keep peak RAM `< 1.0 GiB`.
- **DO NOT open or push any PR to `jasontitus/loopedqwen` yet!** Stage the clean fork/branch locally in `$HOME/Projects/expedition/track-s199-loopedqwen-symbiosis/` + local clone `$HOME/.cache/p241-loopedqwen-pr/` so an independent non-Claude external audit (`SOP-11`) certifies `0H/0M` BEFORE we push to an external maintainer's repository!
- **ZERO internal expedition/swarm IDs** (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#48xx`, `unix_home_path`) anywhere in the outbound `jasontitus/loopedqwen` patch or PR description!

## Mandatory Context to Read First (Bounded `<= 120L` Slices)
1. `$HOME/Projects/expedition/scratch/PORTALS_P241_LOOPEDQWEN.md` (`5952964e...`) — exact line citations for Bugs `B1..B6`, runtime stack (`Python>=3.10`, `vllm>=0.34.0`, `safetensors>=0.4.0`, `huggingface_hub>=0.20.0`, `transformers>=0.45.0`, `numpy>=1.26.0`, `0` custom `.cu`), `P1` Outbound Form-A PR spec, and `EXP-Q95` Inbound Pull spec!
2. Local checkout of `jasontitus/loopedqwen @ e48b14fc6b` (`$HOME/.cache/p241-loopedqwen/` or shallow clone into `$HOME/.cache/p241-loopedqwen-pr/`).
3. `$HOME/Projects/sililoop/` (check `loop_core.py` to see exact interface for `EXP-Q95` inbound `(p_idx, rem_idx)` + RMS-matched `WorkspaceEntry` + `</think>` stopping-token KL guard!).

## Deliverable Part 1 — Outbound Form-A Patch for `jasontitus/loopedqwen` (`P1`, Strictly Zero New Dependencies!)
In a clean git branch `fix/checkpoint-compat-and-loop-guards` atop `jasontitus/loopedqwen @ e48b14fc6b`:
1. **Fix Confirmed Bugs (`B1`, `B2`, `B3`, `B4`, `B5`, `B6`) cleanly & minimally:**
   - **`B1` (CRITICAL):** Fix `run_mlx.py` hardcoded `max_passes=4` & `looped_qwen38.py` checkpoint loading so `max_passes=8` checkpoints (`(7, ...)` pass/rem tensors) load cleanly without silent tensor drops!
   - **`B2`:** Align `install_cuda.sh` TP setting with engine `TP==1` constraint (or clear guard/error message).
   - **`B3`:** Gate `LoopCD` cleanly when runtime `thinking=False`.
   - **`B4`:** Fix `reload_loop_adapters` stale slice caching & prevent in-place topology corruption.
   - **`B5`:** Respect configured `T_max` cleanly even when env-var is unset (never silently index untrained zero slots `3..6`!).
   - **`B6`:** Replace `.splitlines()` JSONL parsing hazard with explicit `"\n"` split, replace bare `assert` in `layers.py:325` with explicit `ValueError`, and confirm clean handling without touching unrelated files.
2. **Add Zero-Dependency Drop-In Module `loop_guards.py` (Strictly Pure Python / PyTorch / NumPy — matching his exact deps, default OFF / opt-in so 100% backward-compatible!):**
   - **FP32 Massive-Outlier Channel Mask for `LoopCD` (`M_out`):** Preserves outlier channels in FP32 without contraction-clamping pre-coda LoopCD extrapolation (honoring exact algebraic separation!).
   - **Interior Riccati Orbit Damper ($\rho < 0.618034$ for interior passes $p \ge 3$):** Prevents hidden-state norm divergence at deep recurrence ($K \ge 4$) while leaving passes `1..2` untouched!
   - **Closed-Loop Innovation-Driven Adaptive Halting (`EchoLock` / norm-gated, `T_min=2`):** Stops recurrence cleanly when residual innovation contracts, cutting wasted passes on easy tokens while bursting on hard spikes!
   - **Optional Form-A `U-1` Calibration Helper (`form_a_u1_quant.py`):** Clean, standalone, pure-PyTorch/NumPy `Sloane Had.16.3 + Zero-Perm ActGram-EF` reference utility (zero custom CUDA, standard safetensors-compatible weight packing/dequant) demonstrating how to compress the `27B` trunk (`54 GB -> ~15.5 GB`) while staying 100% compatible with standard PyTorch/Transformers/vLLM!
3. **Full Self-Contained CPU Mock Test Suite (`tests/test_loop_guards_and_compat.py`):**
   - Runs cleanly on CPU (`CUDA_VISIBLE_DEVICES=""`, tiny synthetic Qwen3.8-like tensors, `< 200 MiB` RAM) testing ALL 6 bug fixes (`B1..B6`), `loop_guards.py` (outlier mask, Riccati damping $\rho < 0.618034$, `EchoLock` halting), AND `form_a_u1_quant.py` (exact Had.16.3 orthogonality + ActGram-EF SQNR gain over contiguous/Had-only on synthetic correlated slabs!), passing **`3x -I` parity** (`-I -B`, `-I -O -B`, `-I -B -W error`)!
   - Save clean `git diff` patch + `PR_DRAFT_LOOPEDQWEN.md` (polite, concise, zero internal IDs!) inside `$HOME/Projects/expedition/track-s199-loopedqwen-symbiosis/`.

## Deliverable Part 2 — Inbound Spec & Pure-CPU Unit Prototype for Our `Moissanite-Labs/sililoop` (`EXP-Q95`)
- Prototype `(p_idx, rem_idx)` scratchpad-vs-commit conditioning + anchor RMS-matched `WorkspaceEntry` + one-sided `</think>` stopping-token KL guard (`lam_stop=0.50`) in `$HOME/Projects/expedition/track-s199-loopedqwen-symbiosis/sililoop_inbound_proto.py` with `3x -I` CPU tests (`test_s199_inbound.py`) ready to benchmark on GPU once `S193`/`S194` close!

## Verification & Hygiene
- `3x -I` parity PASS on BOTH outbound (`test_loop_guards_and_compat.py`) and inbound (`test_s199_inbound.py`) test suites!
- `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s199-loopedqwen-symbiosis" --scripts --safety-scan --include-host-hygiene --strict-ancestors` -> **`PASS (0 leaks, 0 bare asserts, 0 AST_DUP_DEF, 0 internal IDs in outbound diff/PR draft)`**.
- Write `$HOME/Projects/expedition/track-s199-loopedqwen-symbiosis/STAGE1_VERDICT.json` & `STAGE1_REPORT.md` + append row to `verification/AUDIT_LOG.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 300K` tokens.
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (patch path + SHA-256, `B1..B6` fix verification, `loop_guards.py` + `form_a_u1_quant.py` + inbound proto test results, `3x -I` + `audit-check` PASS) AND call `swarm_wait` in the **same final turn**!

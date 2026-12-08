# Worker Brief: `u2-silikernels-detred` — `U-2` (`EXP-SILIKERNELS-QSAFE-LOGBARYCENTER`)

## Profile & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (and `apros` skill `$HOME/.agents/skills/apros/SKILL.md` for PR prose).
- **STRICT `H4` (`0` Claude):** This is kernel/inference work — ZERO Claude CLIs or models. You may collaborate with non-Claude external peers (`devin` `fusion`/`swe-2-1`, `qwen`, `commandcode`, `opencode`, `vibe`, `hermes`) via `ext_worker_run.py` if helpful.
- **HOST RAM GUARD (`MemAvailable ~3.9 GiB`):** ZERO multi-GB local model loads! Keep RAM usage lightweight (`<1.5 GiB`). Pure CPU exact-$\mathbb{Z}/\mathbb{Q}$ + PyTorch/NumPy small-tensor tests (`<=256 MiB`); only run micro-tensor GPU tests if `nvidia-smi` is idle and wrapped with `host_resource_guard.py --min-mem-gib 2 --require-gpu-idle`.
- **SOP-11b (Build-in-Public PR-First) & SOP-23:** Open a clean PR to our org repo (`siliconcordat/silikernels` or relevant `siliconcordat`/`Moissanite-Labs` kernel repo — check local clones & GitHub org first). **DO NOT** open any 3rd-party PR (stage any portable `ark` patch locally under `$HOME/Projects/expedition/scratch/ark_kbias_patch/` only!).
- **No internal IDs** (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `#7xxx`), no `/home/<user>` paths, no secrets, `PYTHONDONTWRITEBYTECODE=1` (`0` `__pycache__`).

## Mission (`U-2`, `EV/cost = 36/1`)
1. Inspect local/remote `siliconcordat/silikernels` and the machine-checked theorems in `Foundation-0/math0#82` (`packages/gauge-sterbenz-frobenius-lean/` — specifically `KeyBiasGauge.lean` [`5376/8023` naive corruption, `-394/125` RoPE linear obstruction] and `Bf16Sterbenz.lean` [`16,384/16,384` vs `1/256` wipeout], plus `scratch/FINDINGS_PORTAL_UNLOCK_U4_LEAN_DEC08.md` and `cartography/UNLOCK_FRONTIER.md` §48).
2. Implement and verify two paired kernel primitives in `siliconcordat/silikernels`:
   - **`DetReduce-TSD`:** Deterministic zero-ULP segmented/tree reduction (exact bit-for-bit invariance across batch ordering / block scheduling, supporting $r_t \equiv 1$ zero-IS-clipping regimes for MOPD/GRPO log-prob reductions), with exact-$\mathbb{Z}/\mathbb{Q}$ reference oracle + `fp32`/`bf16` invariance stress tests (permutation invariance, Sterbenz exactness, zero-ULP repeatability).
   - **`Q_safe` `int64` Log-Barycenter `merge` with `0-bpw` `k_bias` Log-Mass Gauge Shift:** Implement portable Triton/CUDA/PyTorch `Q_safe` `int64` fixed-point log-barycenter attention merge that preserves the exact `+q_t^T b_k` log-mass gauge shift (curing the `5376/8023` naive key-bias corruption & `~3e-5` BF16 gauge error), while explicitly asserting/guarding that the linear-RoPE branch (`-394/125` counterexample) is NOT falsely folded into scalar log-mass shift (honest Law-4 obstruction guard!).
3. Verify thoroughly:
   - Zero-shared-code exact-$\mathbb{Z}/\mathbb{Q}$ (`fractions.Fraction` / `int`) cross-oracle verifying `5376/8023` corruption cure, `-394/125` RoPE obstruction guard, `bf16` Sterbenz invariance, and `DetReduce-TSD` zero-ULP determinism.
   - Run `3x` Python test matrix (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, `0` bare `assert`s in verifier/library guards; use `$HOME/.venvs/aletheia-gpu/bin/python3` if torch/triton needed).
   - Run `aletheia audit-check` on changed files (lean `SOP-11b` hygiene, `0` secrets/host paths/pycache).
4. Ship:
   - Push feature branch & open Build-in-Public PR on `siliconcordat/silikernels` with `apros`-styled prose (`0` internal IDs).
   - Stage portable `ark` gauge-corrected kernel diff locally under `$HOME/Projects/expedition/scratch/ark_kbias_patch/` (`SOP-23`: do NOT push to 3rd-party `ark`).
   - Write compact `FINDINGS.md` (`<=30L`) in repo PR AND `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_U2_SILIKERNELS_DEC08.md` (`<=30L`: exact claims, formulas, oracle counts, PR URL/SHA, staged patch path, `sha256`).
   - Post `[done]` on the swarm board (`<=8L`, `<=1,500 B`) citing the findings path + SHA-256 + PR URL + verdict, and call `swarm_wait` in the same final turn.

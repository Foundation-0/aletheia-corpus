# PR Shipping Task — Fused Triton 3.9.0 Causal Dilated Triangular-Solve Kernel & Paired Operator Study (`Moissanite-Labs/kernels`)

## Objective
Package and open a clean, honest, standalone, zero-host-dependency PR to **`Moissanite-Labs/kernels`** under `studies/triton-causal-dilated-solve/` containing the verified fused Triton 3.9.0 forward+adjoint causal dilated triangular-solve kernel and the honest paired empirical benchmark (including both PASS and FALSIFIED preregistered gates!) from:

`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra18_triton_lfm3_graph/`

**CRITICAL CONSTRAINTS:**
- Work purely on CPU (`CUDA_VISIBLE_DEVICES=""`). Do NOT touch GPU or Lean.
- Stage clone strictly inside `$HOME/.cache/pr_stage/astra18_kernels_ship/` (NEVER `/tmp`). Delete `$HOME/.cache/pr_stage/astra18_kernels_ship/` completely AFTER fresh-clone verification and live PR body re-fetch pass!
- **ZERO host-coupled tampering:** Do NOT edit or alter any sealed preregistration JSON hash! Instead, package a clean standalone zero-host-dependency study folder containing the kernel (`triton_dilated_solve.py`), the CPU reference & exact recurrence checker, the numeric/training/power result tables (`NUM.json`, `E1.csv`, `E2.csv`, `POWER.csv`, `VERDICTS.json` — scrubbed ONLY if any `/home/` path or forbidden internal ID exists in auxiliary metadata, otherwise verify zero leaks directly!), a standalone `verify_study.py` (pure Python stdlib `int`/`Fraction`/`math`/`csv`/`json` — ZERO PyTorch/Triton import required for offline CPU verification, ZERO bare `assert`s!), `README.md`, `REPORT.md`, and `SHA256SUMS`. Cite the original host preregistration SHA-256 (`973a49793203341ffda38835990cb7f6fdaf7a774ed5de4a0dad3e86af4c270e`) honestly as provenance in `REPORT.md`.
- **Mandatory `apros` Gate (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST! Write `README.md`, `REPORT.md`, and the PR body in Raz's crisp, honest technical voice. Verify ALL of them with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` -> **0/0 findings**!
  Zero em dashes (`—`), zero `@`-mentions, zero internal IDs (`ASTRA-16`, `ASTRA-18`, `LPI-*`, `SOP-*`, `EXP-Q*`, `Track S*`, `CS-*`, `KG-*`), zero `/home/<user>` paths, zero model/vendor/CLI names (`codex`, `astra`, `opus`, `claude`, `gpt`, `gemini`, `mistral`, `vibe`, `aletheia`), `WEIGHTS=0`. End the PR body with:
  `Posted via an automated research workflow on behalf of ahrazzle.`

## What to Include & Verify
1. Inspect `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra18_triton_lfm3_graph/` (`ASTRA18_GPU_REPORT.md`, `triton_dilated_solve.py`, `numeric.py`, `modal_check.py`, `NUM.json`, `E1.csv`, `E2.csv`, `POWER.csv`, `VERDICTS.json`) and check `Moissanite-Labs/kernels` existing `studies/` layout and CI workflows.
2. Copy `triton_dilated_solve.py` (cleanly verify ZERO `/home/` paths, ZERO forbidden IDs, ZERO bare `assert`s — replace any bare `assert` with explicit `if not ...: raise ValueError(...)` if present, while preserving kernel semantics 100% identically!) plus clean CSV/JSON telemetry artifacts (`NUM.json`, `E1.csv`, `E2.csv`, `POWER.csv`, `VERDICTS.json`, checking `rg` for zero `/home/` paths or forbidden IDs).
3. Write a standalone pure-Python-stdlib `verify_study.py` (ZERO GPU/PyTorch/Triton dependency for CPU replay, ZERO bare `assert`s) that:
   - Independently re-verifies the exact causal dilated recurrence $u \mapsto w u + v$ and its reverse-scan adjoint VJP $(\bar{y}_t, \bar{a}_t, \bar{b}_t)$ on seeded test lanes in exact rational / FP64 arithmetic against the dense triangular matrix inverse $(I + cL)^{-1}$ and $(I + cL^\top)^{-1}$,
   - Independently checks all 24 numerical correctness entries and 48 spill-free compilation records in `NUM.json` (worst forward `1.80e-7`, worst VJP `3.49e-7`, zero register spills, zero shared-memory bytes),
   - Independently recomputes all E1 speedups (`10/12` `>= 2x`, `12/12` `tok/J >= 1.8x`, `12/12` NLL match `<= 4.27e-7`, multi-scale NLL win `12/12` vs causal attention) and E2 paired-inverse / strict-adaptive / coupled-skew metrics directly from `E1.csv`, `E2.csv`, and `POWER.csv`, confirming every PASS and FALSIFIED verdict honestly,
   - Runs at least **80 independent adversarial mutations** (corrupting forward/VJP tolerances, spill counts, speedups, NLL deltas, energy ratios, CSV totals, recurrence signs, direct-inverse signs, verdict flips) with **100% kill rate (0 survivors)**.
4. Run `3x R4` parity on `verify_study.py` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical outputs + SHA-256.
5. Generate `SHA256SUMS` covering every file in the study directory (excluding `SHA256SUMS` itself).
6. Run full leak & hygiene scan across the entire study folder (`0` `/home/`, `0` forbidden IDs, `0` vendor/model/CLI names, `0` bare `assert`s, `0` binary weights, `apros 0/0` on `README.md` and `REPORT.md`).
7. Create branch `feat/triton-causal-dilated-solve` in `$HOME/.cache/pr_stage/astra18_kernels_ship/kernels`, commit cleanly, push, and open a Ready (non-draft) PR on `Moissanite-Labs/kernels` with an `apros 0/0` PR body (honestly foregrounding BOTH the verified spill-free Triton kernel + `12/12` energy wins AND the honest falsification of the 2/12 speed gate, the 24-step outer-loop vs attention gap, and E2 strict adaptive $\gamma^*$).
8. **Fresh-Clone & Live-Body Verification:**
   - Clone the pushed branch into a fresh directory inside `$HOME/.cache/pr_stage/astra18_kernels_ship/fresh_verify/`, verify `sha256sum -c SHA256SUMS` (`100%` OK) and run `3x R4` parity on `verify_study.py` cleanly inside the fresh clone.
   - Re-fetch the live PR body via `gh pr view <num> -R Moissanite-Labs/kernels --json body --jq .body` and run `verify_apros_gate.py --dupes --strict` on it -> confirm **0/0 findings**!
   - Delete `$HOME/.cache/pr_stage/astra18_kernels_ship/` completely (`rm -rf`) and confirm it no longer exists.

## Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra18_triton_lfm3_graph/ASTRA18_KERNELS_PR_SHIP_RECEIPT.md` (`<= 40` lines) with PR URL, commit SHA, file count, `SHA256SUMS` fresh-clone pass count, `3x R4` SHA-256, mutation kill count, `apros 0/0` confirmation on all prose + live PR body, and stage-dir deletion confirmation.

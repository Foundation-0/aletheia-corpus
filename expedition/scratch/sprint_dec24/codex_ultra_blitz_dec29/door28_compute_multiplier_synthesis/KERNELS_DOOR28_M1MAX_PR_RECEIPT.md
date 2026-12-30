# Kernels PR Receipt: Z21 CSP1 Braided Metal Handoff

## PR

- **URL:** https://github.com/Moissanite-Labs/kernels/pull/84
- **Branch:** `feat/z21-csp1-braided-metal-handoff`
- **Commit:** `cb38e3e5e0db5d02207d98822dd460cc1900562d`
- **Base:** `main` (`bd07957`)
- **State:** OPEN
- **Tag:** `@orda-aska` present in PR body
- **Automated disclosure:** present in PR body

## Staged directory

`studies/z21-csp1-braided/` (23 files, 5506 insertions)

## File list

| File | Source | Notes |
| :--- | :--- | :--- |
| `README.md` | new | apros gate: 0 failures, 0 warnings |
| `M1_MAX_HANDOFF.md` | `M1_MAX_HANDOFF_SPEC.md` | renamed, cleaned; gate: 0/0 |
| `PREREGISTRATION.md` | `PREREG_DOOR28.md` | renamed, cleaned |
| `PREREG_SHA256SUMS` | regenerated | 13 frozen files |
| `SHA256SUMS` | regenerated | 22 entries incl. receipts |
| `z21_octonion_linear.py` | same name | docstrings cleaned, LIVE path fixed |
| `triton_z21_block_gemm.py` | same name | docstrings cleaned |
| `csp1_scan.py` | `door26_scan_snapshot.py` | renamed |
| `braided_stack.py` | same name | SCAN_FILE path fixed, docstrings cleaned |
| `z21_lm.py` | `door28_lm.py` | renamed, `Door28LM` -> `Z21LM` |
| `run_cuda_bench.py` | `run_door28_gpu_bench.py` | renamed, imports updated |
| `run_metal_bench.py` | `run_door28_metal.py` | renamed, kernel prefix `door28_` -> `z21_` |
| `verify_exact.py` | `verify_door28_exact.py` | renamed, imports updated |
| `verify.sh` | same name | upstream audit block removed, `verification/` -> `receipts/` |
| `roofline.py` | same name | `rtx_s49` -> `rtx3080` |
| `schemes.json` | `schemes_door25.json` | renamed, content unchanged (SHA256-pinned) |
| `receipts/exact.json` | regenerated | CPU verification output |
| `receipts/cpu_smoke.json` | regenerated | CPU verification output |
| `receipts/metal_smoke.json` | regenerated | CPU verification output |
| `receipts/interpreter.json` | regenerated | CPU verification output |
| `receipts/offline_sm86.json` | regenerated | CPU verification output |
| `receipts/roofline.json` | regenerated | CPU verification output |
| `receipts/verification.txt` | regenerated | SHA256 of all receipt JSONs |

Excluded from staging: `DOOR28_GRAND_COMPUTE_MULTIPLIER_BLUEPRINT.md` (internal blueprint), `source_receipts.py` (internal expedition paths), `door28_peer_handoff.tar.gz` (binary archive), `astra_ultra_door28.log` and `vibe_kernels_pr.log` (logs), `verification/upstream.json` (internal audit receipt with internal IDs).

## CPU re-verification (R4 3/3)

Environment: `$HOME/.venvs/aletheia-gpu/bin/python3` (torch 2.15.0+cu132, triton 3.9.0), `CUDA_VISIBLE_DEVICES=""`.

| Script | `-I -B` | `-I -O -B` | `-I -B -W error` | Byte-identical 3/3 |
| :--- | :---: | :---: | :---: | :---: |
| `verify_exact.py` | rc=0 | rc=0 | rc=0 | yes |
| `run_cuda_bench.py --smoke` | rc=0 | rc=0 | rc=0 | yes |
| `run_metal_bench.py --smoke` | rc=0 | rc=0 | rc=0 | yes |
| `triton_z21_block_gemm.py` (TRITON_INTERPRET=1) | rc=0 | rc=0 | rc=0 | yes |
| `triton_z21_block_gemm.py --offline-sm86` | rc=0 | rc=0 | rc=0 | yes |
| `roofline.py` | rc=0 | rc=0 | rc=0 | yes |

18/18 runs passed. All 6 receipt types byte-identical across 3 interpreter modes.

## apros gate results

Command: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>`

| File | Failures | Warnings | Notes |
| :--- | :---: | :---: | :--- |
| `README.md` | 0 | 0 | clean |
| `M1_MAX_HANDOFF.md` | 0 | 0 | clean |
| PR body | 1 | 0 | A6 `@orda-aska` at-mention |

The A6 at-mention on the PR body is a justified exception. The apros skill states: "Keep it only when the thread is external to that account and the mention is genuinely needed, for example pinging a different maintainer on an upstream PR." This PR pings `@orda-aska`, a peer collaborator on a separate M1 Max machine, for benchmark replication. The task explicitly requires this tag. The gate flags it as a candidate; the skill says "a hit is a candidate, never a verdict."

## Hygiene scan

Zero internal IDs (`Door N`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `CLOUD-U*`, `EXP-Q*`) in any committed filename, file content, or PR body. Zero host paths (`/home/<user>`). Zero secrets. Zero binary weight files. Zero `__pycache__`. Zero `.tar.gz` archives.

## Worktree cleanup

- Temporary worktree `/tmp/kernels-door28-handoff` removed with `git worktree remove --force`.
- `git worktree list` shows only the main checkout: `[REDACTED_SECRET:unix_home_path]/Projects/Moissanite-Labs/kernels bd07957 [main]`.
- Branch `feat/z21-csp1-braided-metal-handoff` persists on remote at `cb38e3e`.

# NANO SHIP RECEIPT — GPU_STRIKE5 deliverable to Moissanite-Labs/kernels

## PR

- **PR number: 71** (the request said #106; the repo's next available number was 71, so the PR landed as #71)
- URL: https://github.com/Moissanite-Labs/kernels/pull/71
- State: OPEN, draft
- Branch: `feat/dory-bridge-equilibrium-loops-and-v4-sweep` -> `main`
- Commit SHA: `56dfacea37a812549c3ac38d00d182252c926fb9`
- Author and committer: `shahid arifuddin <shahid@askaconsult.com>`, zero `Co-Authored-By` trailers
- Path in repo: `experiments/dory_bridge_equilibrium_loops_and_v4_sweep/`

## Mechanical fixes landed (R1-R3)

- R1: `src/launch.py:35` now reads `RESOURCE_GUARD_ACTIVE` (default `"1"`, tolerates unset for direct runs); internal `ALETHEIA_*` name removed.
- R2: `stage.sh:7-8` uses `py="${PYTHON:-python3}"` and `guard="${RESOURCE_GUARD_SCRIPT:-}"`; when the guard var is unset the launcher invokes `${PYTHON:-python3}` directly. `reproduce_cpu.sh:5` defaults to `${PYTHON:-python3}`. `README.md:23` uses neutral `python3 -I -B src/windows.py`; README guard var renamed to `RESOURCE_GUARD_SCRIPT` to match the code.
- R3: explicit `static_cast<unsigned>(...)` on all 4 guarded grid-dim expressions (`src/project.cu:105,109,148`, `src/fit.cu:99`).

## Verification results

- `nvcc -arch=sm_86 -std=c++17 -O3 -Xcompiler=-Wall,-Wextra,-Werror,-Wconversion -c` on `project.cu` and `fit.cu`: both exit 0, zero warnings.
- `bash -n stage.sh` and `bash -n reproduce_cpu.sh`: clean.
- CPU replay via `reproduce_cpu.sh` (3 modes, `-I -B`, `-I -O -B`, `-I -B -W error`): all exit 0, "CPU replay passed" each time (run with `PYTHON` override because system python3 lacks NumPy).
- `verify_apros_gate.py README.md --dupes --strict`: PASS 0/0. `BENCHMARK.md --dupes --strict`: PASS 0/0.
- PR body gate before posting: PASS 0/0. Live read-back via `gh pr view` gate: PASS 0/0 (body byte-identical to staged file except GitHub's trailing newline).

## SHA256SUMS

- Regenerated after R1-R3: **60 entries**, covering 100% of files in `experiments/dory_bridge_equilibrium_loops_and_v4_sweep/` (61 files minus the manifest itself).
- `sha256sum -c SHA256SUMS`: **60/60 OK**, exit 0.
- Manifest SHA-256: `48cadb9069fc91a8d8dae0998f6ace328e3a7032d19c03ebe94a438b51f628a7`.

## Zero-bloat / hygiene scans (all zero)

- `.safetensors`/`.bin`/`.pt`/`.pth`/`.ckpt`/`.gguf`/`.o`/`.so`: 0. ELF magic files: 0. `__pycache__/`: 0.
- Bare `assert` AST scan over all `.py`: 0.
- Internal IDs (`GPU_STRIKE*`, `LPI-*`, `SOP-*`, `Track S*`, `AUDIT-*`, `EXP-Q*`, `CS-*`, `#45xx`): 0.
- Literal `/home/` host paths: 0. Agent/vendor names: 0 (scan includes decompressed `.csv.gz` contents).

## CI + CodeQL (all green)

25/25 checks `pass`, 0 non-pass, including:

- `cpu-build-and-hygiene`: pass
- `Analyze (actions)` (CodeQL): pass
- `Analyze (python)` (CodeQL): pass
- `CodeQL` umbrella: pass
- `verify-exact16-freivalds-secded` (3.11/3.12/3.13): pass
- `verify-had16-avx512-rht` (3.11/3.12/3.13): pass
- `verify-holosphere-receipts-and-abi` (3.11/3.12/3.13): pass
- `verify-monarch2-fwht-head` (3.11/3.12/3.13): pass
- `verify-sm120-nvfp4-fwht-sass` (3.11/3.12/3.13): pass
- `verify-smem-canary-folded-fwht` (3.11/3.12/3.13): pass
- `verify-v720-packet-lut` (3.11/3.12/3.13): pass

## Cleanup

- Deleted `/tmp/ship_kernels_pr106`, `/tmp/pr106_body.md`, `/tmp/pr106_live.md`.

Status: SHIPPED_100PCT_GREEN

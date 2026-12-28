# NANO SHIP RECEIPT — GPU STRIKE7 v5 flagships Dory state and Pareto eq PR

**Status: SHIPPED_CI_GREEN**

- PR: #73 — https://github.com/Moissanite-Labs/kernels/pull/73 (draft)
- Repo: Moissanite-Labs/kernels; branch `feat/v5-flagships-dory-state-and-pareto-eq` (fresh from `origin/main`)
- Commit: `54b932d4092df2437f7442b20c46a1893d2c85fa`
- Author & committer: shahid arifuddin <shahid@askaconsult.com>, zero Co-Authored-By trailers
- Path: `experiments/v5_flagships_dory_state_and_pareto_eq/` (88 files: 87 hashed + SHA256SUMS)
- Source `deliverable/` untouched; all work in a mktemp clone, removed after push
## R1 fix (blinded audit CONDITIONAL_PASS, Gate 5)

- `src/bridge.py`: inner loops at old lines 441/444 renamed `t` -> `state_tensor`
  (references inside those two loops only); outer `for i, t in enumerate(seq)` at :414 untouched.
- New `src/bridge.py` SHA-256: `139a12d50fbf722c5b01e5c2c205c8e45f4790f38d3914a81b2e96a4dacd790c`
- Only the `src/bridge.py` entry in `SHA256SUMS` updated; no other file embeds that hash.
- All other 86 files byte-for-byte identical to the audited deliverable.

## Verification (CPU-only, `CUDA_VISIBLE_DEVICES=""`, GPU never touched)

- AST scan, 13 `.py` files: 0 shadowed nested loop variables, 0 asserts.
- `sha256sum -c --status SHA256SUMS`: exit 0, 87/87 OK. `git ls-files`: 88/88 tracked; none ignored.
- Hygiene: 0 `.pyc`, 0 `__pycache__`, 0 weights, 0 ELF, 0 `/home/` paths, 0 internal IDs, 0 vendor names.
- `nvcc -arch=sm_86 -std=c++17 -O3 -Xcompiler=-Wall,-Wextra,-Werror,-Wconversion -c` on `src/project.cu`:
  exit 0, 0 warnings; object deleted.
- `reproduce_cpu.sh` (3 modes `-I -B`, `-I -O -B`, `-I -B -W error`): exit 0, byte-identical output,
  SHA-256 `46bef3e9232f8896179f465e4f3ef0c776a0de7f911489dc086f7aa7dcb84ff9` (matches audited receipt;
  R1 functionally neutral), 0 `__pycache__`.
- `verify_apros_gate.py --dupes --strict`: README.md and RESULTS.md both `0 failure(s), 0 warning(s)`.

## PR body and live read-back

- Body follows PR #72 conventions; once-per-thread footer present exactly once.
- Staged body gate: `0 failure(s), 0 warning(s)`.
- Live read-back (`gh pr view 73 --json body`): gate `0 failure(s), 0 warning(s)`;
  body matches staged file (GitHub trailing newline only).

## CI + CodeQL: all 25 checks PASS, 0 failures

- CodeQL: `Analyze (actions)`, `Analyze (python)`, `CodeQL` all pass; `cpu-build-and-hygiene` pass.
- 21 verify jobs pass (Python 3.11/3.12/3.13): exact16-freivalds-secded, had16-avx512-rht,
  holosphere-receipts-and-abi, monarch2-fwht-head, sm120-nvfp4-fwht-sass,
  smem-canary-folded-fwht, v720-packet-lut.

Temp workdir `/tmp/tmp.QrnzfEZP05` and scratch files removed.

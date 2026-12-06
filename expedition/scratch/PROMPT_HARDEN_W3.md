# Surgical Hardening Pass: Mission W3 (`AUDIT_W3.md` P1 + P2 Closures)

You are operating inside `$HOME/Projects/expedition/studies/astra_weight_space_dec05/`.
ONLY edit W3 files (`w3_micro_braid.py`, `test_w3_micro_braid.py`, `w3_results.json`). DO NOT touch any `w1_*`, `w2_*`, `HALO_*`, `*.lean`, `lake*`, or `lean-toolchain` files!

## Exact Findings to Close (`AUDIT_W3.md`)
1. **P1 (`w3_micro_braid.py:23-38`, cold-host startup / CLI `--help`):**
   - Defer `select_cpu_wheel()` + `torch` import cleanly or run CLI `--help` parsing cleanly (or keep `select_cpu_wheel()` well-documented with clear `E_CPU_WHEEL` error mentioning how to install/use CPU PyTorch `<500 MiB` RSS, while making sure `python3 -I -B w3_micro_braid.py --help` exits `0` even on a host without UV cache!). Keep the strict CPU-wheel guard before loading `torch` during experiment execution so RSS stays `<500 MiB` and CUDA Torch is never silently imported!
   - Also keep `MOD.torch` accessible for `test_w3_micro_braid.py` (e.g., via a helper `ensure_torch()` called before running experiments/tests, or lazy loader called inside `test_w3_micro_braid.py` and `main()`).
2. **P2 (`test_w3_micro_braid.py:53-67`, stronger regression anchors):**
   - Pin the exact buggy `Eq.(33)` rational witness (`Fraction(133722607, 694575)`) from `exact_oracle()` in `test_w3_micro_braid.py`.
   - Pin exact R5 negative-control multiplicities (`12` total rejections across the `7` named error codes: `E_SHIFT: 1, E_TOPOLOGY: 1, E_PERSIST: 1, E_READ_NULL: 2, E_QUADRATURE: 1, E_NEG_VAR: 3, E_NONFINITE: 3`).
   - Add an explicit **variance-only** read-null perturbation test (varying nuisance input variance `u_nuis` while holding nuisance mean at `0`, confirming `0.0` output mean drift AND `0.0` output variance drift under `HBRI`, vs nonzero variance drift without `HBRI`!).

## Strict Verification Requirements
- Run `$HOME/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) for:
  1. `w3_micro_braid.py --help` (`RC=0`)
  2. `w3_micro_braid.py --write-json w3_results.json` and `w3_micro_braid.py --check` under ALL 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`), verifying `0 B` stderr, identical SHA-256 matching `w3_results.json`, and `<500 MiB` peak RSS.
  3. `test_w3_micro_braid.py -v` under ALL 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
- Zero `__pycache__`, zero bare `assert`s, zero `/home/` strings, LF-only UTF-8.

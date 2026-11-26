# External & Deterministic Delta Audit — `Moissanite-Labs/holosphere#12` (R2 Delta)

- **Target Repository:** `Moissanite-Labs/holosphere` (`isPrivate == false`, PR `#12` / `fix/issue-4-cert-ci-and-digests`, reviewing delta `a656d8d7d3802a0f2b938707e4156f722a81a7e3..35e8bd38e63b8da9363d4fc5f13233461b69479b`)
- **Commit Reviewed:** `35e8bd38e63b8da9363d4fc5f13233461b69479b` (`2` files changed: `README.md`, `Makefile`)
- **External Provenance:** Dual external doc-to-code reviews (`claude 2.1.332` `sonnet`, `vibe 3.1.4` `deepseek-v4-1-flash-1017`) + direct `/dev/shm` verification & cross-checks against `holosphere/kernels/ptxas_check.py`, `Makefile`, and `.github/workflows/ci.yml`
- **Verdict:** **`PASS`**

---

## 1. 2-File R2 Delta SHA-256 Manifest

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `README.md` | 136 | 20708 | `ed45d645ba8de0e4cca9f34129e0147713dca7b6f2566a4bdb8993d22baa5751` |
| `Makefile` | 73 | 3686 | `d13fa1487f4632fd811e7457bf1f0e9cd1bcf449ae6fd950af3aae4f2a210553` |

---

## 2. Deterministic Verification & External Confirmations (`PASS`)

- **Mergeability:** `git merge-tree --write-tree HEAD origin/main` exits `RC=0`.
- **Makefile Targets (`cuda-verify-ptxas`, `help`, `audit-hygiene`):**
  - `make help` exits `RC=0` with single consolidated `.PHONY` covering all `12` targets (`cuda-build` scoped to the `27`-kernel `su2_holonomy_scan_sm86.cu` unit, `cuda-build-all` compiling all `40/40` core/`S117`/`V3` kernels via local `nvcc`, `cuda-verify-ptxas` verifying `13` pinned `nvcc 13.4.92` receipts + `27`-kernel `SU(2)` source SHA).
  - `make cuda-verify-ptxas` (`holosphere/kernels/ptxas_check.py --verify-receipts --json`) exits `RC=0`, reporting `receipt_verified_zero_spill_kernels = 13` (`S117` `11/11` + `V3` `2/2`), `total_kernels_catalogued = 40`, `core_su2_expected_kernels = 27`, and `core_su2_cu_sha256 = "8171710f675fbc0fa5e5f723c5a3d127a4918ab69e0b876134bec7c106f77155"` (matching `8171710f…` in `README.md:62`).
  - `holosphere/kernels/ptxas_check.py:68-72` (`parse_ptxas_verbose`) confirmed to enforce `sf == 0 and ss == 0 and sl == 0` fail-closed (`PTXAS_SPILL_DETECTED`).
  - `Makefile:34-36` (`lean-verify`) confirmed to invoke both `--check --json` and `--verify-all-lean --json`, and `.github/workflows/ci.yml:49-95` (`verify-lean-51`) confirmed to run Lean `4.36.0` `--check --json`, `--verify-all-lean --json`, and `3`-mode isolated `-I` `lean/test_holosphere_lean_r5.py`.
  - `PYTHON=.../.venvs/aletheia-gpu/bin/python3 make audit-hygiene` (`tests/test_repo_hygiene.py -v`) passes **`2 / 2 OK`** (`0` bare asserts, `0` host-path leaks, `0` forbidden weight files, `0` `__pycache__`). (Under a minimal Python lacking `torch`, `test_02` and `torch`-dependent tests fail on `ModuleNotFoundError: No module named 'torch'`.)
- **Isolated `3× -I` Full Test Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** With `torch`-equipped `.venv` Python (`CUDA_VISIBLE_DEVICES=""`), `tests/run_all.py` passes **`42 / 42 OK` (`errors=0`, `failures=0`, `skipped=0`)** across all `3` modes with identical `summary_sha256 = "41221cfa74972e0edaee62582be2d82003c9fd1bce57e6b8934e8f62146445d7"`.
- **Hygiene & Pre-Existing Scan Note:** `README.md` + `Makefile` delta adds `0` host-path leaks and `0` new hardware/energy claims (preserving `mJ/tok†`/`W†` uncontrolled-telemetry exclusions). `aletheia safety-scan` flags `2` pre-existing `CYA-GAP-03` clean lines at `Makefile:62-63` (`find ... -exec rm` / `-delete`) inherited unchanged from `origin/main`.

---

## 3. Non-Blocking Documentation Polish Notes

1. **`README.md:62` Precision:** Naming `--verify-all-lean` explicitly alongside `--check` and printing the full `core_su2_cu_sha256` (`8171710f675fbc0fa5e5f723c5a3d127a4918ab69e0b876134bec7c106f77155`) rather than `8171710f…` makes offline verification self-contained; noting `nvcc 13.4.92` on `cuda-build-all` aligns with the pinned receipt toolchain.
2. **CI Branch-Protection Wording:** Referring to `verify-lean-51` as the "live `verify-lean-51` CI job" rather than "required" avoids depending on external branch-protection settings outside the repository.

# External-CLI & Deterministic Delta Audit — `Moissanite-Labs/silikernels#4` R2 (`AUDIT-SILIKERNELS-PR4-R2-DELTA`)

- **Date:** `2026-11-26` (CDT / UTC `07:05–07:10Z`)
- **Board Dispatch:** `#3457` (`@coordinator` -> `@council-router`)
- **Target Publish Branch / Head:** `publish/silikernels-s116-s117-v3-frontier` · Branch `feat/holosphere-s116-s117-v3-frontier-sm86` (`Moissanite-Labs/silikernels#4` R2)
- **Commit Range Audited:** `44eccad8dfa38bcc397c45420680d62d0020c585..437e52c069fb3fd0042b0b4d137d22189152a481` (`1` strict-FF commit over R1, `+361/-262` across `11` files, DCO `Signed-off-by: shahid arifuddin <shahid@askaconsult.com>`)
- **External CLIs Executed (`SOP-11` Zero-Model-Pollution Prompts, Isolated Snapshot `snap_repo`):**
  1. `claude 2.1.332` (`--effort medium`, resumed session `a07d2505-f876-4cc3-b525-a03e2567e4d6`, `7,680 B` output) -> **`PASS` (with non-blocking hardening advisories)**
  2. `vibe 3.1.4 --model zai-glm-5-3-flash` (resumed session `bf47714f-96f4-ee72-a653-be217d4d2af6`, `8,192 B` output) -> **`PASS` (with non-blocking hardening advisories)**
- **Source Working Copy Integrity:** `48/48` `PRE == POST` SHA-256 identical (`DIRTY=0`, `0` home-directory/secret leaks, `0` `.pyc`, `0` GPU runs, `0` `/dev/video*` or `/dev/snd/*` opens)

---

## Final Verdict: **`PASS`**

All review items from `grk-proof` Review `6069504740` Item 1 and `#3457` hold across both independent external CLI runs and deterministic local verification. Only non-blocking hardening notes (`N1`–`N4`) remain and do not affect correctness, provenance integrity, or CI gating.

---

## 1. Fail-Closed Source & Zone-B Binding Verification (`verify/verify_holosphere_receipts.py` & `test_verify_holosphere_receipts_r5.py`)

- **`_verify_live_source_binding()` (`verify/verify_holosphere_receipts.py:341-364`) + `LIVE_RESULT_BINDINGS` (`:161-186`) + `EXPECTED_PARENT_COMMIT_SHA` (`:152`):**
  - Enforces exact string equality on `cu_rel`, live `.cu` SHA-256 (`cu_sha256`, plus `cu_kernels_sha256` for `s117_v1`), `parent_commit_sha == 44eccad8dfa38bcc397c45420680d62d0020c585`, `mlos_zone_b_receipt_file`, and `mlos_zone_b_receipt_sha256`.
  - **`verify_zone_b_mlos_receipt()` (`verify/verify_holosphere_receipts.py:306-338`):** Enforces `schema == "mlos-run-receipt/v0.1"`, `determinism_zone == "B"`, `clean_hardware_run is True`, `anomalies == []`, `git_head == EXPECTED_PARENT_COMMIT_SHA`, `execution.exit_code == 0` (rejecting `bool`), `thermal_throttled is False`, and canonical `receipt_sha256` recomputation matching pinned `ZONE_B_MLOS_RECEIPTS` (`:154-159`).
- **Hostile Tamper Sweeps (`80` external probes + cross-file rotations + `6` independent probes):**
  - Missing keys, `null`, `bool` (`True`/`False`), `int`, `list`, `""`, short hex prefix (`44eccad8`), uppercase hex, `../` path traversal, pointing `cu_rel`/`cu_sha256` to another valid committed `.cu` file, and swapping/rotating valid `mlos_zone_b_receipt_*` bindings across all `4` Zone-B runs **every single case failed closed** with `ERR_LIVE_CU_BINDING`, `ERR_LIVE_MLOS_BINDING`, `ERR_MLOS_CLEAN`, or `ERR_MLOS_SHA`.
- **Mutation & Determinism:**
  - `aletheia mutate verify/verify_holosphere_receipts.py --work-root . --guards require_ok --max-mutants 0`: **`31 / 31 = 100.0%`** kill rate (`0` survived, `null_mutant: passed`).
  - `python3 -I -B verify/test_verify_holosphere_receipts_r5.py` (and `python3 -I -B -m unittest discover -s verify -p test_verify_holosphere_receipts_r5.py`): **`3/3` tests `OK`**, `0` bare `assert` statements in `verify/*.py` AST.

---

## 2. Live Zone-B Hardware Replays, `.cu` Hashes, `README.md` Parity & Cross-Repo ABI Claims

1. **Zero `.cu` Edits Between R1 & R2:**
   - `44eccad8dfa3..437e52c069fb` modifies `0` files under `cuda/`, so committed `.cu` bytes at `HEAD` equal the replayed parent `44eccad8dfa38bcc397c45420680d62d0020c585`:
     - `cuda/sm86/holosphere_megakernel_sm86.cu`: `bb64939cec09ff2cbab74c79f056a2b7fa89bc1b6e1de6502650701a3d49a0b6` (matches `s116_phase2b_gpu_results.json`)
     - `cuda/sm86/holosphere_h256_chunk32_sm86.cu`: `ade82cc9fb7c7196c34bb6ecadeaf521bfe17db9b1e37197a768e3b2e52b6af5` (matches both `cu_sha256` & `cu_kernels_sha256` in `s117_live_rtx3080_zone_b_results.json`, and `cu_sha256` in `s117_live_v2_d512_zone_b_results.json`)
     - `cuda/sm86/holosphere_v3_frontier_sm86.cu`: `61173b2c635f7bce1098b4f72bc92bf6fa9c6ba2b8b7f716d86c921cc94d4707` (matches `s117_v3_frontier_live_gpu_results.json`)
2. **Zone-B ML-OS Telemetry Receipts (`4/4` Verified):**
   - Sequential hardware executions logged `06:58:03Z -> 06:59:27Z` (`959.697 ms`, `69,105.838 ms`, `7,060.121 ms`, `6,507.646 ms`), NVIDIA RTX 3080 Laptop GPU driver `615.78.08`, `git_head == 44eccad8dfa38bcc397c45420680d62d0020c585`, `clean_hardware_run: true`, `anomalies: []`, `thermal_throttled: false`, `exit_code: 0`:
     - `receipts/mlos_zone_b_s116_phase2b.json`: `bec7b99bd4023dac4953e806f59c948f596cf69f470e36c9ed37a44270c917d8` (`bec7b99b…`)
     - `receipts/mlos_zone_b_s117_live.json`: `fef9d2696e639ef82e3892a3e45a87e74201e9f0cdf21576ecbbd85594029cba` (`fef9d269…`)
     - `receipts/mlos_zone_b_s117_v2_d512.json`: `699c3d05958a8c274c04662f3cdcfee59049a0ce1f6ab6647d2183f1bb9923fa` (`699c3d05…`)
     - `receipts/mlos_zone_b_s117_v3_frontier.json`: `feecc7487bc03c860148d559f76abd7ea705b6ab323572bfe91be37e0266bdf1` (`feecc748…`)
3. **`README.md` (`:31-34`, `:91`) Exact Numeric & Derived Reconciliation:**
   - **V3 Frontier (`README.md:31`):** `148,153.42 tok/s`, `221.18 ms / 12L` (`221.1761`), `13,362.35 mJ = 0.4078 mJ/tok derived` (`13362.35 / 32768 = 0.407787`), `2.4056×` (`speedup_vs_choice_b_532ms`), `20.50 µs/tok` (`20.5038`), `21.52 µs/tok` (`21.5184`), `46,471.91 tok/s`, `2.2275 mJ/tok`, matched `T=8192` `21.24` / `22.24 µs/tok` (`21.2371` / `22.2406`, diff `1.0035 µs/tok`, `44,962.83 tok/s`), `1.96e-7` (`1.960239e-07`), `16/16` canary / `1/1` DED.
   - **S117 Chunk32 & `v2_d512` (`README.md:32`):** Choice B `61,509.22 tok/s`, `1.2535×` over Choice A `49,071.12 tok/s`, `3.28e-6` `gS` diff (`3.27976886e-06`), `598.83 MiB` live peak VRAM, `26.21 µs/tok` (`26.2082`) / `27.41 µs/tok` (`27.4079`), `1.103 mJ/tok` (`1.10319`), `9.097×` (`speedup_vs_v1_249_32us: 9.0967`), `1.83e-7` (`1.83181755e-07`).
   - **S116 Megakernel (`README.md:33`):** `33.37 µs/tok` (`33.365256`), `0.750 mJ/tok` (`0.749584`), `10.09×` (`10.089786`), `2.93×` (`2.932053`), `543.22 GB/s` (`543.216065`), `1.22×–1.39×` (`1.220114`–`1.390839`), `1.057 µs/branch` (`1.05744`), `3.97 TOPS` (`3.96647`), `1.69×` (`1.692238`), `0.0` rollback drift.
4. **Cross-Repo Razor ABI Claims (`README.md:34`, Independently Verified Public PRs & Local Repos):**
   - `Moissanite-Labs/silisense#2`: `MERGED` (`d621fd00c95cf7b589a40a624ac73086cbb72239`); `diff -u` against `silisense/include/razor_abi_4byte_sys.h` shows identical struct definitions, alignments, static offsets (`64 B` canary + `16 B` rollback), and inline helpers (diff limited to `SPDX-License-Identifier`, include guard, and 2 comment lines).
   - `Moissanite-Labs/holosphere#3`: `MERGED` (`1c790ac225e869506e651fcb88f7c90fa1613e6a`); byte-identical to `include/razor_abi_4byte_sys.h` (`SHA-256 = b6e30ae8cf53983d4cfcc7979234ba9da2e3522b1252c88ca7a0d2f86dccfd3c`).

---

## 3. Isolated Snapshot Gate Runs (CPU-Only, Clean After)

- `make verify-holosphere`: **`PASS`** (`RAZOR_ABI_C11_CXX17_UBSAN_PASS=1` via `gcc -std=c11` & `g++ -std=c++17` `-fsanitize=undefined`; 3-mode `-I -B`, `-I -O -B`, `-I -B -W error` deterministic output `status=PASS`, `holosphere_kernels=50/50`, `summary_sha256=3f12df0d90f2b2d0b270b8f70e707335bdf9f0104a4ea801153a3ba7090da2c6`, `3/3` R5 tests `OK`).
- `make check-holosphere-zero-spill` (CPU-only `nvcc --ptxas-options=-v` compile, cleaned immediately via `make clean`): **`HOLOSPHERE_ZERO_SPILL_VERIFIED=1 (23 kernels)`** (`0` spills/stack frames across all 23 new HoloSphere kernels; `50/50` total with `su2_holonomy_scan_sm86.cu`).
- `aletheia audit-check . --lean-audit --strict-ancestors --safety-scan --strict-unseeded --json`: **`PASS`** (`48` files scanned, `leak_count=0`, `safety_findings_count=0`, `bare_assert_count=0`, `lean_findings_count=0`, `ancestor_permissions.passed=true`).

---

## 4. Non-Blocking Hardening Advisories (Not Required for R2 `PASS`)

- **`N1` (Standalone Symlink Check):** `_verify_live_source_binding()` (`verify/verify_holosphere_receipts.py:348-350`) checks `cu_path.is_file()` without rejecting `cu_path.is_symlink()` if called in isolation; non-exploitable inside `verify_all()` because `verify_ptxas_spec()` pins the `.cu` hash against `ptxas` receipts.
- **`N2` (Tamper-Test Expansion):** `test_verify_holosphere_receipts_r5.py` exercises `pop(cu_sha256)`, zeroed `cu_sha256`/`cu_kernels_sha256`, zeroed `mlos_zone_b_receipt_sha256`, zeroed `parent_commit_sha`, and wrong `cu_rel`; external tamper probes verified wrong-type (`bool`/`int`/`list`), `mlos_zone_b_receipt_file`, `../` traversal, and swapped valid receipts also fail closed.
- **`N3` (Docstring Drift Only):** `verify/verify_holosphere_receipts.py:15` module docstring retains R1 figures (`148,382 tok/s ... 20.51/21.52 us`); no check reads this docstring.
- **`N4` (Named Legacy Speedup Baselines):** Speedup keys `speedup_vs_choice_b_532ms` (`2.4056×`) and `speedup_vs_v1_249_32us` (`9.0967` -> `9.097×`) evaluate against the fixed denominator named in their JSON key (`532 ms` / `249.32 us`) rather than the slightly slower fresh Choice B (`532.7331 ms`, `2.4086×`) or fresh v1 (`249.3671 us`, `9.0983×`); conservatively understated and transparently documented in `README.md:31-32`.

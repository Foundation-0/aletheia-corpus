# Clean-Room Verification Report — `AUDIT-152` (`Track S52`)

- **Audit ID:** `AUDIT-152` (Independent Clean-Room Verification, Zero Shared Code)
- **Target:** `Track S52` (`track-s52-aletheion-silicon-kernel-foundry/`, frozen at `#1856`, `18` files)
- **Overall Verdict:** **`PARTIAL/FRAGILE`**
  - **Pillar 1 (`sm_86` PTX/SASS `.cu`) & Pillar 2 (`AVX-512` `.c`):** **`VERIFIED`** on live bare-metal hardware (`15/15` kernels `0 B` stack/spill, `0` `LDL/STL`, `0` compiler warnings, `648.64 Gw/s` / `14.96 INT8 TOPS`, `265.21 Mw/s` exact `hampack.c` with `0` mismatches, `0.0` `max_abs_err` VNNI GEMV).
  - **Python Tooling & Report (`aletheion_fast_mutate.py`, `aletheion_display.py`, `aletheion_therm_display_guard.py`, `aletheion_thermal_rosen_guard.py`, `ALETHEION_SILICON_FOUNDRY_REPORT.md`):** **`2` HIGH + `3` MEDIUM + `1` LOW** concrete defects (`S52-VER-01..06`) requiring a crisp R2 hardening pass before shipping PRs to `Foundation-0/aletheia` and `Foundation-0/aletheia-shell`.
- **Isolation & Hygiene:** Executed strictly inside ephemeral `0o700` snapshot (deleted upon completion); source directory verified untouched (`18/18` SHAs unchanged, `PYC=0`, `ELF=0`, `0` GitHub pushes).

---

## 1. Frozen 18-File Source Manifest (Verified Unchanged Pre/Post Audit)

| File | Lines | Bytes | Mode | SHA-256 |
| :--- | ---: | ---: | :---: | :--- |
| `aletheion_sm86_ptx_foundry.cu` | `1710` | `85407` | `0644` | `f52c864a7c105ddeba3374502a95699913888827b10431e21eb1902f5eb64db6` |
| `aletheion_avx512_a16_decoder.c` | `877` | `43470` | `0644` | `3c295e417b366073640838630f5c14ce3d12fdd6a87383da3a7ac33a57a9f3fb` |
| `aletheion_fast_mutate.py` | `980` | `40240` | `0644` | `13a91937a499038a0081ecc41d0c4cdb328912b942bfb4f86fd5617c9f0f0bb4` |
| `aletheion_thermal_rosen_guard.py` | `663` | `27800` | `0644` | `9f773f7103ce40be7ecbe6ff928376006821388833c1a18da874e116a8e4df9d` |
| `aletheion_therm_display_guard.py` | `527` | `22243` | `0644` | `1c66c321361ebe3dd174ddf1ea55014db5dae3604bb35ba8c3a2dc97d02cfd0c` |
| `aletheion_display.py` | `522` | `21504` | `0644` | `f019f092778b8c7bd137f93479571012e4fed8684c04d72c6857463d9620d86a` |
| `ALETHEION_SILICON_FOUNDRY_REPORT.md` | `123` | `17544` | `0644` | `c0c05ab61b4dafb605bd1e50c56506c17c4ac0d29ac343028bfc81b956512f69` |
| `test_aletheion_silicon_foundry_r5.py` | `274` | `14736` | `0644` | `5a99d333ace4a52e25ed30af5764eb98a8624673ba41632d3ed18f7673ad22cf` |
| `thermal_characterization_receipt.json` | `477` | `13726` | `0644` | `055413202962f28aa1a346bc81958c612d375ae4578fe9dfa73ac8e9806c5f21` |
| `sm86_ptx_sass_inspection.json` | `300` | `7437` | `0644` | `d891e606d95644e33f390e9f23d31e35c2c90577308350f41a2384e96968b19d` |
| `sm86_ptx_foundry_results.json` | `54` | `6292` | `0644` | `91795747699f365061dbec2d1820d31d895d9bbd0a244b3abcf3038910a2a3d8` |
| `fast_mutate_benchmark_receipt.json` | `124` | `4155` | `0644` | `8cf21747e70eb06cd178c6b0b123d462a60d4b1e2ef9323582f56a17855266a8` |
| `mlos_sm86_zone_b_receipt.json` | `91` | `2621` | `0600` | `f087512fc411fa0a87fc78476722fa43c69142d122542a7c5f99aae858f193b2` |
| `thermal_live_post_optimization.json` | `62` | `1990` | `0644` | `e913215926c53477ff0df070caeb4adc046b669632f7b9cfdf82e6a474dea616` |
| `avx512_a16_benchmark_results.json` | `32` | `1932` | `0644` | `324b8791577a0aa2588c1df282b0fc8b991e003976caddd07e88018c977030bb` |
| `display_dp3_power_delta_receipt.json` | `34` | `858` | `0644` | `b8e5e26d2f2c59fa74cf3c13d8f19983d013f666cbc0ea4494e3b71d6d8a7104` |
| `aletheion-therm-display-guard.service` | `16` | `393` | `0644` | `16017b03561d9451b1c4c752357d13df91dd1929aacb5ea89be6be733fd9231f` |
| `avx512_isa_inspection.json` | `15` | `311` | `0644` | `a15510fabae8abb4ab43fbbe9974b4b510a19d50524c4a997bc0eac98f1baf4e` |

---

## 2. Independent Verification Receipts (What Passed `100.0%`)

### 2.1 Pillar 1 — Bare-Metal Ampere `sm_86` PTX & SASS (`VERIFIED`)
- **Fresh Clean-Room Build:** `/opt/cuda/bin/nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v aletheion_sm86_ptx_foundry.cu` compiled **`15/15` entry kernels** with **`0` B stack frame, `0` B spill stores, `0` B spill loads, and `0` compiler warnings**.
- **Fresh `cuobjdump -sass` Opcode Verification:** **`LDL=0`, `STL=0`**, `LDG_128=95`, `LDGSTS=4`, `IMMA=4`, `LOP3=952`, `PRMT=505`, `POPC=70`, `IDP_4A=256`, `SHFL=221`, `HFMA2=96`.
- **Fresh Live GPU Spot-Check (`mlos gpu-lease --mode train`):**
  - `total_verify_failures = 0`, `0` syndrome errors across all `20` shape×arm runs, `0` bit-exact mismatches on standalone `WHT_8` (`171.53 Gw/s`) and `H_16` (`170.94 Gw/s`).
  - `STREAM Triad = 356.53 GB/s` (`92.83%` of `384.06 GB/s` peak).
  - `A16_preenc_dp4a_r1_l2off` (`8192×14336`): **`648.64 Gw/s`** (`365.12 GB/s` phys, **`1.2973 TB/s` FP16-equiv**, `102.41%` Triad, `rel_l2 = 6.77e-08`).
  - `batched_b32_cp_async_imma_gemm` (`B=32`): `4096×14336` = **`12.8585 INT8 TOPS`** (`0.2923 ms`, `rel_l2 = 3.43e-07`); `8192×14336` = **`14.9588 INT8 TOPS`** (`0.5025 ms`, `rel_l2 = 3.44e-07`).
- **Ring-0 Zone-B Receipt (`mlos_sm86_zone_b_receipt.json`, `0o600`):** `clean_hardware_run: true`, `determinism_zone: "B"`, `exit_code: 0`, `anomalies: []`, `linux_kmd_baseline_vram_mib: 2`, `graphics_processes: []`.

### 2.2 Pillar 2 — Native Intel `i9-11900H` `AVX-512` (`VERIFIED`)
- **Fresh Clean-Room Build:** `gcc -O3 -march=native -mavx512f -mavx512bw -mavx512vl -mavx512vbmi -mavx512vpopcntdq -mavx512vnni -funroll-loops -fopenmp -Wall -Wextra` compiled with **`0` warnings**.
- **Fresh `objdump -d` ISA Counts:** Exact match to `avx512_isa_inspection.json`: `vpermb=18`, `vpermi2b=6`, `vpermt2b=14`, `vpopcntq=20`, `vpdpbusd=12`.
- **Fresh Live Execution (`OMP_PROC_BIND=spread OMP_PLACES=cores`):**
  - `total_verify_failures = 0`, `0` syndrome errors, `0` bit-exact mismatches on bit-packed `A_16` decode and `0.0` `max_abs_err` on fused VNNI GEMV (`A_16` `8T` = `96.74 Gw/s`, `Block-H2` `8T` = `96.25 Gw/s`).
  - Exact `siliquant#77` enumerative `hampack.c` (`L=16, n=32, 136b, 18B/32w, bound=1207`, `262,144` groups / `8,388,608` weights): `rank_errors=0`, `decode_errors_ref=0`, `decode_errors_opt=0`, **`bit_exact_mismatches=0`**, hitting **`265.21 Mw/s`** at `16T` (`12.93×` over local `20.52 Mw/s` scalar).

### 2.3 Pillar 3 & 4 + Add-Ons Baseline Gates
- **Pure-$\mathbb{Z}/\mathbb{Q}$ Rosen Thermal Guard (`aletheion_thermal_rosen_guard.py`):** Independently verified exact discriminant `-7/85` at `T_cpu=92°C`, `-4/85` at `89°C`, `0` at `T_gpu=78°C`, `BAT0` `charge_control_end_threshold = 80`, monotonic 8-point curves, and `thermal_characterization_receipt.json` / `display_dp3_power_delta_receipt.json` consistency with Report §3.
- **Display Controller (`aletheion_display.py`):** `0/6` Lua injection bypasses (`DP-3"; os.execute("id")--`, newlines, `]]`, backticks, empty string, and `eDP-1` disable all cleanly rejected); brightness floor `>= 20%` enforced.
- **Parallel Mutator (`aletheion_fast_mutate.py`):** Verified live bit-identical SHA-256 parity vs serial `aletheia.mutator.run_mutation_suite` across `workers in {1, 4, 8}` on standard test suites, AND verified **`0` leftover `/dev/shm/aletheion_fmut_*` directories** on normal exit, `FastMutateError`, and simulated `KeyboardInterrupt`.
- **4-Mode `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`):** All `5/5` Python scripts exit `0` with bit-identical `stdout` ×4; `test_aletheion_silicon_foundry_r5.py` `6/6 OK` ×4.
- **`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`:** **`PASS`** (`18` files scanned, `5/5` R4 scripts passed, `0` safety findings, `0` bare asserts, `0` CRLF, `0` leaks, `PYC=0`, `0` ELF binaries).

---

## 3. Concrete Defects Found (`S52-VER-01..06`)

### `S52-VER-01` [HIGH] — `aletheion_fast_mutate.py`: Hardlink-Slot `st_nlink > 1` Semantic Divergence & `copytree` Symlink Dereferencing (`L646, L722`)
- **Finding 1 (Hardlink Semantic Breakage):** `_materialize_hardlink_slot` (`L646`) hardlinks all sibling files from `template_root` into every worker slot (`slot_0..slot_{W-1}`), leaving every sibling file with `st_nlink = effective_workers + 1 >= 2` (even for `workers=1`, `st_nlink == 2`).
- **Live Reproducer:** A Zone-B test checking `os.lstat("sibling_cert.json").st_nlink == 1` passed **`PASS (4/4)`** under serial `aletheia.mutator.run_mutation_suite`, whereas `aletheion_fast_mutate.run_fast_mutation_suite(..., workers=4)` failed with **`FastMutateError: BASELINE_TEST_FAILED (rc=42)`**.
- **Finding 2 (External Symlink Dereferencing):** `shutil.copytree(src_root, template_root, ...)` (`L722`) uses default `symlinks=False`, silently copying targets of external symlinks inside `src_root` into `/dev/shm` and raising an uncaught `shutil.Error` on dangling symlinks.
- **Required Fix (essential before `Foundation-0/aletheia` `--workers` PR):** Reject symlinks inside `src_root` fail-closed (or mirror `aletheia` symlink policy), and materialize per-slot copies inside `/dev/shm` `tmpfs` (still RAM-backed!) rather than cross-slot hardlinks so every worker preserves exact `st_nlink == 1` semantics with serial `aletheia mutate`.

### `S52-VER-02` [HIGH] — `aletheion_display.py:136` & `aletheion_therm_display_guard.py:313`: Unconditional `os.chmod(state_path.parent, 0o700)` Crash & Missing Symlink/Hardlink Guards
- **Live Reproducer:** Calling `disp.save_guard_state(Path("/tmp/probe.json"), {...})` or `tdg.save_state(Path("/tmp/probe.json"), {...})` executes `os.chmod("/tmp", 0o700)`, crashing with raw uncaught **`PermissionError: [Errno 1] Operation not permitted: '/tmp'`**. Passing `--state-file "$HOME/state.json"` would silently mutate `$HOME` permissions to `0o700`.
- **Additional Hardening Gaps in Both Writers/Readers:** `load_guard_state` / `load_state` follow symlinked state files (`.is_file()`); `save_guard_state` / `save_state` silently overwrite symlink targets via `os.replace` without rejecting symlinks or hardlinks (`st_nlink > 1`), do not loop `os.write` on short writes, do not unlink `tmp` on write/replace failure, and do not `os.fsync` the parent directory.
- **Required Fix:** Only `chmod 0o700` newly created private state subdirectories (never arbitrary existing parent dirs like `/tmp` or `$HOME`); enforce `O_NOFOLLOW` + `S_ISLNK`/`st_nlink <= 1` guards, full write loop, temp unlink on error, and parent `fsync`.

### `S52-VER-03` [MEDIUM] — `ALETHEION_SILICON_FOUNDRY_REPORT.md`: Stale Table 1.2 Numbers vs On-Disk `sm86_ptx_foundry_results.json` & Missing File Citation (`L29–46, L68`)
- **Receipt Drift:** After the `#1856` re-run that added `ptx_cp_async_mma_a16_gemm_b32`, `ALETHEION_SILICON_FOUNDRY_REPORT.md` Table 1.2 still cites pre-`#1856` measurements that diverge from on-disk `sm86_ptx_foundry_results.json`:
  - `STREAM Triad`: Report `356.59 GB/s` (`92.85%`) vs disk `356.6835 GB/s` (`92.871%`).
  - `A16_preenc_dp4a_r1_l2off` (`8192×14336`): Report `647.48 Gw/s` (`1.2950 TB/s`) vs disk `646.5090 Gw/s` (`1.2930 TB/s`).
  - `A16_preenc_dp4a_r2_l2pin` (`4096×14336`): Report `633.87 Gw/s` vs disk `627.7394 Gw/s`.
  - `A16_live_repair_dp4a_r2_l2pin` (`4096×14336`): Report `437.91 Gw/s` vs disk `351.2291 Gw/s` (`-19.8%`).
  - `A16_H16_warp_shfl_zero_shmem_r2_l2pin` (`4096×14336`): Report `446.08 Gw/s` vs disk `371.9560 Gw/s` (`-16.6%`).
  - `A16_fp16_hfma2` L2-pin gain (`8192×14336`): Report claims `+8.39%` (`403.48 -> 437.32`) vs disk `+5.62%` (`410.3327 -> 433.3846`).
- **Missing File Reference (`L68`):** Report cites `thermal_pre_battery_limit.json`, which does not exist in the 18-file directory.
- **Required Fix:** Sync Report Table 1.2 verbatim to on-disk `sm86_ptx_foundry_results.json` and remove the missing `thermal_pre_battery_limit.json` reference.

### `S52-VER-04` [MEDIUM] — Sub-55% Live `aletheia mutate` Kill Rates on All Three Guard/Display Scripts
- Live `aletheia v2.0.0 mutate --max-mutants 0 --work-root . --add-cwd` against `test_aletheion_silicon_foundry_r5.py` returned **`FAIL`** across all three modules:
  - `aletheion_thermal_rosen_guard.py`: **`19/38` (`50.0%`, `19` survived)**
  - `aletheion_display.py`: **`11/24` (`45.83%`, `13` survived)**
  - `aletheion_therm_display_guard.py`: **`25/46` (`54.35%`, `21` survived)**
- **Required Fix:** Expand `test_aletheion_silicon_foundry_r5.py` to achieve `100%` mutation kill rates on the target Python modules before opening PRs to `aletheia` / `aletheia-shell`.

### `S52-VER-05` [MEDIUM] — Uncaught Raw Exceptions on Malformed Inputs (`aletheion_fast_mutate.py:574,595` & `aletheion_display.py:152`)
- **Live Reproducers:**
  - `fmut.run_fast_mutation_suite(mod, "python3 'unclosed", ...)` -> raw `ValueError: No closing quotation` (uncaught by `FastMutateError`).
  - `fmut.run_fast_mutation_suite(mod, "python3 t.py", snap_root=nonexistent)` -> raw `FileNotFoundError` (uncaught by `FastMutateError`).
  - `disp.build_lua_monitor_cmd(None, disabled=True)` / `build_lua_monitor_cmd(123, ...)` -> raw `TypeError` inside `re.fullmatch` (uncaught by `DisplayError`).
- **Required Fix:** Enforce `type(output) is str` before regex checks and wrap `shlex.split` / `os.lstat` exceptions into `FastMutateError`.

### `S52-VER-06` [LOW] — Non-ASCII `.isdigit()` (`26` sites) & Float-Division Rounding in Sysfs Parsers
- `aletheion_thermal_rosen_guard.py` (`15`), `aletheion_display.py` (`6`), and `aletheion_therm_display_guard.py` (`5`) call `.isdigit()` (which accepts non-ASCII Unicode digits such as `"²"` where `int()` raises `ValueError`); `aletheion_display.py:192` and `aletheion_therm_display_guard.py:285` use float division `round(100 * cur / max)` rather than exact integer rounding `(100 * cur + max // 2) // max`.

---

## 4. Recommendation & Ship-Readiness Split
1. **`siliquant#77` / Bare-Metal Silicon (`aletheion_sm86_ptx_foundry.cu` + `aletheion_avx512_a16_decoder.c`):** **`VERIFIED`** — ready to reference/stage immediately after syncing Report Table 1.2 (`S52-VER-03`).
2. **`Foundation-0/aletheia` `--workers` PR & `Foundation-0/aletheia-shell` Display/Thermal Guard PR:** Apply a crisp R2 fix closing `S52-VER-01` (eliminate cross-slot hardlink `st_nlink > 1` divergence + reject symlinks in `src_root`), `S52-VER-02` (stop `chmod 0o700` on arbitrary parent dirs + harden state I/O), and `S52-VER-04..06` before landing.

# Clean-Room Sign-Off Report: `AUDIT-MLOS-UX582HS-R2` & `AUDIT-ALETHEIA-SHELL-HUD`

- **Audit IDs:** `AUDIT-MLOS-UX582HS-R2` & `AUDIT-ALETHEIA-SHELL-HUD`
- **Auditor:** `peer-weaver` (independent zero-shared-code clean-room verification in isolated `0o700` snaps; both snaps deleted post-audit; source repos untouched `SRC_DIRTY=0`; `0` GitHub pushes)
- **Date (UTC):** `2026-11-24T12:42Z`
- **Combined Verdicts:**
  - **`AUDIT-MLOS-UX582HS-R2`** (`Moissanite-Labs/ml-os @ bf24ac10daf2171bb86da0d08b79f637e1e00298`): **`VERIFIED`** — ALL `3/3` R1 defects (`MLOS-UX-01..03`) `100.0%` CLOSED, `0` bypasses, `81/81` (`100.0%`) diff-line AST kills, live `ahraz` silicon & `stamp-run` green. **Cleared for immediate Ready PR push to `Moissanite-Labs/ml-os`!**
  - **`AUDIT-ALETHEIA-SHELL-HUD`** (`Foundation-0/aletheia-shell @ 58f17c7c7669ed3f7066a0601bc27021ff28c9f8`): **`VERIFIED`** — `0` defects, `0` bypasses, `nvcc -arch=sm_86` zero-warning compile, `3/3` mocked `hyprctl` paths + `9/9` hostile CLI checks pass, `3/3` merge-tree `RC=0`. **Cleared for immediate Ready PR push to `Foundation-0/aletheia-shell`!**

---

## 1. `AUDIT-MLOS-UX582HS-R2` (`Moissanite-Labs/ml-os`) -> **`VERIFIED`**

### 1.1 Git, DCO, 6-File Manifest & `2/2` Merge-Tree
- **Branch / Commit:** `fix/ux582hs-live-silicon-probe-and-vram-baseline`, `HEAD=bf24ac10daf2171bb86da0d08b79f637e1e00298`, `PARENT=f8e7d2a1edf7a30b1b2a082eb189aed47d5f0c40`, `TREE=0f3bf706eb224282f49ce9356147dddd4f403955`, `FF_VS_f8e7d2a1=0 1`, `DCO=2/2`, `0` edits to `profiles/` or `blueprints/`, `SRC_DIRTY=0`.
- **Read-Only `git merge-tree --write-tree` (`2/2 RC=0`):**
  - vs `origin/main` (`28bcd490`): `RC=0` (`0f3bf706eb22`)
  - vs `origin/PR#6` (`9b7ccd89`): `RC=0` (`d8a513599390`)
- **6-File Manifest (Bit-Identical Match):**
  - `docs/GEMINUS_NATIVE_HANDOFF.md` (`55` L, `5,931` B, `810c3682...`)
  - `docs/omarchy-4.5-ux582hs-monitors.lua` (`29` L, `1,545` B, `c8488e25...`)
  - `src/ml_os/probe.py` (`839` L, `32,091` B, `c56623f2...`)
  - `src/ml_os/stamp_run.py` (`444` L, `16,206` B, `9bdd3610...`)
  - `tests/test_gpu_lease_and_stamp_run.py` (`456` L, `20,375` B, `72e585ab...`)
  - `tests/test_probe_and_compiler.py` (`457` L, `22,376` B, `38c8791e...`)

### 1.2 Independent Adversarial R1 Defect Closures (`MLOS-UX-01..03` — `100.0%` CLOSED)
- **`MLOS-UX-01` (`11/11 PASS`, `0` failures):** All `5/5` R1 fail-open bypass reproducers (`Processes\n`, `Processes\n        Not Supported`, renamed `PID : 1200`, MIG-headers-only without `Process ID`, multi-GPU second GPU missing `Processes`) + `6` extra probes (unknown key after valid PID, GPU1 empty `Processes` + GPU2 `None`, duplicate `Processes : None` then empty, negative PID `-1`, valid `PID=0`, valid multi-GPU `None`) verified exact!
- **`MLOS-UX-02` (`8/8 PASS`, `0` failures):** `tuple` `G` process at `0 MiB` triggers `DESKTOP_GPU_PROCESS_ACTIVE:start:1proc`; empty `tuple ()` at `2 MiB` Linux passes clean; malformed `str`/`dict` `graphics_processes`, `bool`/`float` `non_compute_desktop_vram_mib`, and `bool` `compute_vram_mib` all fail closed with `INVALID_TELEMETRY_TYPE`; `compute_linux_kmd_baseline_mib(..., max_baseline_mib=True)` returns `0`.
- **`MLOS-UX-03` (Diff-Line AST `BoolOp` + `Compare`, `28bcd490..HEAD`):**
  - `src/ml_os/probe.py`: `35` `BoolOp` + `25` `Compare` = **`60/60` (`100.0%`, `surv=0`)**
  - `src/ml_os/stamp_run.py`: `7` `BoolOp` + `14` `Compare` = **`21/21` (`100.0%`, `surv=0`)**
  - **Total:** **`81/81` (`100.0%`, `surv=0`)** *(chained-op comparisons decompose to `90` in author's sweep; zero survivors under both counts)*.

### 1.3 Pytest, 4-Mode Parity, Live `ahraz` Silicon & `audit-check`
- `aletheia-py -O -B -W error -m pytest -p no:cacheprovider -v`: **`18/18 PASSED`** (`1.44s`).
- 4-mode `unittest` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`): **`18/18 OK` ×4**.
- `mlos adapt --check`: `ux582hs-rtx3080-8gb` (`566c9192...`) & `vmtest-qemu-x86_64` (`9b21e12e...`) `2/2 PROFILE_VALID`; `mlos compile --verify-dir blueprints/ux582hs-rtx3080-8gb`: **`VERIFY_ZERO_DRIFT_OK`**.
- Live `mlos probe --json`: `igpu_pci=0000:00:02.0`, `igpu_model != null`, `gpu_processes_queried=True`, `graphics_processes=[]`, `linux_kmd_baseline_vram_mib=2`.
- Live `mlos gpu-lease --mode train -- mlos stamp-run --profile profiles/ux582hs-rtx3080-8gb.toml --zone B --require-gpu --strict-anomalies -- python3 -B -c "pass"`: **`clean_hardware_run=True`**, `anomalies=[]`, `kmd=2`, `receipt_sha256=4ba28f3ed9b037f314bd857c41010d8dd280a37286c69508a93f9e5acf70516a`.
- Clean-snap `aletheia audit-check --strict-ancestors --safety-scan`: **`PASS`** (`49` files, `0` findings, `0` leaks, `0` CRLF, `0` bare `assert`s).

---

## 2. `AUDIT-ALETHEIA-SHELL-HUD` (`Foundation-0/aletheia-shell`) -> **`VERIFIED`**

### 2.1 Git, DCO, 4-File Manifest & `3/3` Merge-Tree
- **Branch / Commit:** `feat/ahraz-silicon-probe-and-screenpad-hud`, `HEAD=58f17c7c7669ed3f7066a0601bc27021ff28c9f8`, `PARENT=44031f75895cd1cd2778519272dc7980976b6f0b`, `TREE=f7c87741e6bd0a8faffe31dbfebcbebc0faa106c`, `FF_VS_44031f75=0 1`, `DCO=2/2`, **`0` touches to `bin/prep-boot-drive.sh`**, `SRC_DIRTY=0`, `SRC_PYC=0`.
- **Read-Only `git merge-tree --write-tree` (`3/3 RC=0`):**
  - vs `origin/main` (`5557bc0d`): `RC=0` (`f7c87741e6bd`)
  - vs `feat/prep-boot-drive` (`5cdff716`): `RC=0` (`f7c87741e6bd`)
  - vs `origin/PR#2` (`bb5d80de`): `RC=0` (`46204ef45b22`)
- **4-File Manifest (Bit-Identical Match):**
  - `bench/rtx3080_sm86_silicon_probe.cu` (`A`, `375` L, `17,734` B, `0o644`, `ec8b6d42...`)
  - `bin/launch-screenpad-hud.sh` (`A`, `257` L, `8,048` B, `0o755`, `2375b75c...`)
  - `configs/omarchy-4.5-ux582hs-monitors.lua` (`A`, `29` L, `1,473` B, `0o644`, `7f2d2de9...`)
  - `tests/test_aletheia_shell_r5.py` (`M`, `978` L, `48,254` B, `0o755`, `f74b919d...`)

### 2.2 Verification, Host `nvcc` Compile & Adversarial CLI Checks
- **Shell & CUDA Compile Checks:**
  - `bash -n bin/*.sh`: **`5/5 OK`** (`0` syntax errors).
  - `/opt/cuda/bin/nvcc -O3 -std=c++17 -arch=sm_86 -c bench/rtx3080_sm86_silicon_probe.cu`: **`rc=0`**, **`0` warnings/stderr**, `64,568`-byte valid `sm_86` object (zero GPU execution; temp object deleted).
- **4-Mode Parity & `--self-test`:**
  - `tests/test_aletheia_shell_r5.py` (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`): **`7/7 OK` ×4**.
  - `bin/toroid-hud.py --self-test` (`gpu_ring0_ok="OK"`, `gpu_ring0_violation_caught=true`) & `bin/verify_epistemic_integrity.py --self-test` (`clean_verified=true`): **`2/2 rc=0`**.
- **Independent Adversarial CLI Probes on `bin/launch-screenpad-hud.sh`:**
  - `--dry-run`: `rc=0`, emits both `hl.dsp.exec_cmd(...)` and classic `hyprctl dispatch exec` lines.
  - `--once --json`: `rc=0`, valid canonical JSON (`['gpu', 'memory', 'roster', 'schema', 'status', 'toroid']`).
  - `9/9` hostile CLI inputs (`--workspace 0/-1/11;id`, `--interval 0`, `--window 0`, `--monitor "DP-3;id"/"DP 3"`, `--bogus-flag`, missing value `--workspace`): **`9/9` fail closed `rc=2`**.
  - Mocked `hyprctl` (`3/3`): (1) Omarchy Lua `rc=0` with hostile quotes/single-quotes/backslashes in `--atlas` -> `backend=omarchy-lua` properly escaped; (2) Lua fails `rc=7` -> cleanly falls back to `backend=classic-hyprland`; (3) both fail -> fails closed **`rc=1`**.
- **Hygiene & `audit-check`:**
  - `0` `/dev/null` file writes (only `5` standard shell `>/dev/null 2>&1` redirects in `launch-screenpad-hud.sh`).
  - `aletheia v2.1.0 audit-check . --strict-ancestors --safety-scan --scripts bin/toroid-hud.py bin/verify_epistemic_integrity.py tests/test_aletheia_shell_r5.py`: **`PASS`** (`17` files, `3/3` R4, `0` findings). *(Note: running the unreleased `PR #35` R2 `safety.py` across the full repo flags `1` pre-existing, untouched line at `bin/restore-and-verify.sh:141` [`find_delete`], with **`0` findings across all `4/4` files touched by this PR**.)*

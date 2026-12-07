# Clean-Room Verification Report: `AUDIT-MLOS-UX582HS`

- **Audit ID:** `AUDIT-MLOS-UX582HS`
- **Target Repository & Commit:** `Moissanite-Labs/ml-os` (`fix/ux582hs-live-silicon-probe-and-vram-baseline`), `HEAD=f8e7d2a1edf7a30b1b2a082eb189aed47d5f0c40`, `PARENT=28bcd490cebf73fa8b14b1779c1f5b4b8d93cc9c` (`origin/main`), `TREE=b83f10ecdff4bf31aa7ff73b0ea56768e8a63c73`
- **Auditor:** `peer-weaver` (independent clean-room audit in isolated `0o700` snap; zero shared code with author; snap deleted post-audit; source checkout left untouched `SRC_HEAD=f8e7d2a1...`, `SRC_DIRTY=0`; `0` GitHub pushes)
- **Date (UTC):** `2026-11-24T12:22Z`
- **Verdict:** **`PARTIAL/FRAGILE`** — All live `ahraz` silicon fixes, 4-mode test parity, CLI gates, `audit-check`, and `2/2` merge-tree checks pass, **but `3` concrete, live-reproduced adversarial defects (`1` HIGH fail-open `PIDS` parser bypass + `2` MED guard/mutation coverage gaps: `MLOS-UX-01..03`) should be closed in a crisp ~25-line R2 FF before pushing to `Moissanite-Labs/ml-os`!**

---

## 1. Git, DCO, Manifest & Read-Only Merge-Tree Verification

- **Commit & Scope:** `DCO=1/1` (`Signed-off-by` present), `0` edits to `profiles/` or `blueprints/`, strictly `6` files (`5` modified, `1` added).
- **Read-Only `git merge-tree --write-tree` (`2/2 RC=0`):**
  - vs `origin/main` (`28bcd490`): **`RC=0`** (`tree=b83f10ecdff4bf31aa7ff73b0ea56768e8a63c73`)
  - vs `PR #6` (`9b7ccd89`): **`RC=0`** (`tree=af9f3ab78933f7bbbc15de9f356fdfb84113aef4`)

| Status | File | Lines | Bytes | Mode | SHA-256 (Bit-Identical Match) |
| :---: | :--- | ---: | ---: | :---: | :--- |
| `M` | `docs/GEMINUS_NATIVE_HANDOFF.md` | `55` | `5,931` | `0o644` | `810c368222748f531f5e204c6414712ead28be1e98d8d130b2b630050c996ba0` |
| `A` | `docs/omarchy-4.5-ux582hs-monitors.lua` | `29` | `1,545` | `0o644` | `c8488e256727267cee39792835ed69fcfcc6d5bf90d12c7b8dbde3f92908698e` |
| `M` | `src/ml_os/probe.py` | `811` | `31,017` | `0o644` | `c9e9e2c1d67a11e3fb8862386b748a3ae224c9437ed027b45619f39001c6888f` |
| `M` | `src/ml_os/stamp_run.py` | `434` | `15,685` | `0o644` | `2aa1963d986b83f908a285bfea14ae911dd1ebc257193f32389a96abe0974512` |
| `M` | `tests/test_gpu_lease_and_stamp_run.py` | `350` | `15,607` | `0o644` | `814d7f0042c288572118685f40599a259566096f52a43b47dbb5a3cb28a85d22` |
| `M` | `tests/test_probe_and_compiler.py` | `345` | `15,955` | `0o644` | `a9784b09e486f4db8e6b82bfaa5fe8c44c7a93c21fbacbe18f92528fcea0233d` |

---

## 2. What Passed `100.0%` (Live `ahraz` Silicon, CI Parity & Hygiene)

- **Live Hardware `lspci -Dnn` & Failure Modes:**
  - Live on `ahraz`: `0000:00:02.0 VGA compatible controller [0300]: Intel Corporation TigerLake-H GT1 [UHD Graphics] [8086:9a60] (rev 01)` and `0000:01:00.0` GA104M RTX 3080 Mobile.
  - Mocked `lspci` error modes (`rc=1`, `rc=0` empty stdout, `rc=127` missing binary) all cleanly return `igpu_pci=None`, `igpu_model=None`, `dgpu_pci=None` without raising.
- **Live `nvidia-smi -q -d PIDS`:** Confirmed `KMD Version : 615.78.08`, `Attached GPUs : 1`, `GPU 00000000:01:00.0`, `Processes : None`.
- **Pytest & 4-Mode `unittest` Parity (`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`):**
  - `aletheia-py -O -B -W error -m pytest -v`: **`18/18 PASSED`** (`0.95s`, `rc=0`).
  - `unittest` in `-I -B`, `-I -O -B`, `-I -B -W error`, and `PYTHONHASHSEED=42 -B`: **`18/18 OK` ×4** (`rc=0` ×4).
- **CLI Gates & Live `gpu-lease` + `stamp-run`:**
  - `mlos adapt --check`: `ux582hs-rtx3080-8gb` (`566c9192...`) & `vmtest-qemu-x86_64` (`9b21e12e...`) BOTH `PROFILE_VALID` (`rc=0`).
  - `mlos compile --verify-dir blueprints/ux582hs-rtx3080-8gb`: **`VERIFY_ZERO_DRIFT_OK`** (`rc=0`).
  - Live `mlos probe --json`: `igpu_pci="0000:00:02.0"`, `igpu_model != null`, `dgpu_arch="sm_86"`, `dgpu_vram_mib=8192`, `non_compute_desktop_vram_mib=2`, `gpu_processes_queried=True`, `graphics_processes=[]`, `linux_kmd_baseline_vram_mib=2` (`rc=0`).
  - Live `mlos gpu-lease --mode train -- mlos stamp-run --profile profiles/ux582hs-rtx3080-8gb.toml --zone B --require-gpu --strict-anomalies -- python3 -B -c "pass"`: **`clean_hardware_run=true`**, `anomalies=[]`, `pstate="P0"`, `memory_used_mib=2`, `linux_kmd_baseline_vram_mib=2`, `receipt_sha256=9569b90e50b25cf76122318567272ebbc613327dc9b54cd1fb45501becd1f75e` (`rc=0`, `8.443 ms`).
- **Clean-Snap `aletheia audit-check --strict-ancestors --safety-scan`:** **`PASS`** (`49` files scanned, `12` `.py`, `4` `.json`, `0` CRLF, `0` pycache, `0` leaks, `0` bare `assert`s, `0` safety findings, `0` ancestor permission findings, `0` symlinks).
- **Baseline Adversarial Guard Matrix (`10/10` Expected Core Policies Verified):**
  - Linux `0 / 2 / 4 MiB` verified zero-process -> `clean=True`; Linux `5 MiB` -> `WDDM_OR_DESKTOP_VRAM_NONZERO`; Linux `2 MiB` with `gpu_processes_queried=False` or `gpu_processes_queried=1` (int) -> `WDDM_OR_DESKTOP_VRAM_NONZERO`; Linux `G` or `C+G` at `0 / 2 MiB` -> `DESKTOP_GPU_PROCESS_ACTIVE`; Windows / Darwin `2 MiB` -> `WDDM_OR_DESKTOP_VRAM_NONZERO`.

---

## 3. Concrete Live-Reproduced Defects (`MLOS-UX-01..03` — Crisp R2 FF Required)

### `MLOS-UX-01` [HIGH] — Fail-Open `Processes` Section Bypass in `parse_nvidia_smi_pids` (`src/ml_os/probe.py:124-196`)
- **Root Cause:** When `key == "Processes"` and `val == ""` (`L162-164`), `parse_nvidia_smi_pids` immediately sets `saw_section = True; in_processes = True` and **never checks that at least one valid `Process ID` entry was parsed** before the section closes or EOF arrives, nor that every `GPU ...` header in multi-GPU output contains its own `Processes` section. Any unrecognized line inside `in_processes` while `current is None` is silently ignored.
- **Five Live-Reproduced Fail-Open Bypasses (All Return `(True, ())`, Falsely Enabling the Linux `<= 4 MiB` KMD Allowance):**
  1. Truncated output (`"GPU 00000000:01:00.0\n    Processes\n"`) -> `(True, ())`
  2. Indented driver refusal (`"GPU 00000000:01:00.0\n    Processes\n        Not Supported\n"`) -> `(True, ())`
  3. Renamed/future PID label (`"GPU 00000000:01:00.0\n    Processes\n        PID : 1200\n            Type : G\n"`) -> `(True, ())`
  4. MIG-header-only block with zero `Process ID` entries (`"GPU 00000000:01:00.0\n    Processes\n        GPU instance ID : N/A\n        Compute instance ID : N/A\n"`) -> `(True, ())`
  5. Multi-GPU output where GPU 1 is truncated / missing `Processes` (`"GPU 00000000:01:00.0\n    Processes : None\nGPU 00000000:02:00.0\n"`) -> `(True, ())`
- **Recommended Fix (~10 lines):** Track `in_gpu_block`, `gpu_saw_processes`, and `section_had_entries`. Require (a) `section_had_entries > 0` whenever `Processes` had an empty value (`val == ""`), (b) `gpu_saw_processes is True` for every `GPU ...` block before switching blocks or returning at EOF, and (c) fail closed on unexpected keys inside `in_processes` (allowlist `GPU instance ID`, `Compute instance ID`, `Process ID`, `Type`, `Name`, `Used GPU Memory`).

### `MLOS-UX-02` [MED] — Type & Container Fail-Closed Gaps (`src/ml_os/stamp_run.py:297,303`, `src/ml_os/probe.py:234`, `tests/test_gpu_lease_and_stamp_run.py:561`)
1. **`tuple` `graphics_processes` Silently Dropped (`stamp_run.py:297`):** `NvidiaProbeTelemetry.graphics_processes` is typed `tuple[dict[str, Any], ...]`, yet `evaluate_telemetry_anomalies` checks `isinstance(graphics_procs, list)` (`L297`). Passing `start_gpu={"graphics_processes": ({"pid": 1, "type": "G"},), "non_compute_desktop_vram_mib": 0}` returns **`anomalies=[]`** (silently dropping `DESKTOP_GPU_PROCESS_ACTIVE`!).
   - *Fix:* Accept `isinstance(graphics_procs, (list, tuple))` consistently at both `L297` and `L305` (and fail closed on any non-`None` non-sequence value).
2. **`bool` `max_baseline_mib` Accepted in `compute_linux_kmd_baseline_mib` (`probe.py:234`):** Unlike `stamp_run.py:310`, `probe.py:234` omits `type(max_baseline_mib) is int`, so `compute_linux_kmd_baseline_mib(host_os="linux", desktop_vram_mib=1, gpu_processes_queried=True, graphics_processes=[], max_baseline_mib=True)` returns **`1`** instead of `0`.
   - *Fix:* Add `type(max_baseline_mib) is int and max_baseline_mib >= 0`.
3. **Comment/Test Mismatch + `bool` Telemetry Handling (`test_gpu_lease_and_stamp_run.py:561`, `stamp_run.py:303`):** Comment `# 7` claims to test `bool non_compute_desktop_vram_mib` but passes integer `2`; passing `non_compute_desktop_vram_mib=True` with `gpu_processes_queried=False` actually returns `anomalies=[]` because `type(True) is int` is `False`! Either flag non-`None` non-`int` `non_compute_desktop_vram_mib` / `compute_vram_mib` as malformed telemetry (`INVALID_TELEMETRY_TYPE`) or explicitly test `max_linux_kmd_baseline_mib=True` & `non_compute_desktop_vram_mib=True` matching the documented contract.

### `MLOS-UX-03` [MED] — Diff-Line AST `BoolOp`/`Compare` Survivors (`25/78` Total: `17/49` in `probe.py`, `8/29` in `stamp_run.py`)
Independent diff-line AST `BoolOp` (`OP_SWAP` + `SUBCOND_DEL`) & `Compare` sweep (`28bcd490..f8e7d2a1`) killed **`53/78` (`67.9%`)** and exposed **`25` concrete guard survivors** due to missing targeted unit tests:
- **`src/ml_os/probe.py` (`32/49` killed, `17` survived):**
  - `L204` (`rc != 0 or not out.strip()`): both subconditions survive (no test with `rc=0, out=""` or `rc=1, out="Processes : None"`).
  - `L230` (`compute_linux_kmd_baseline_mib`): deleting `len(graphics_processes) == 0`, `type(desktop_vram_mib) is int`, or `0 < desktop_vram_mib <= max_baseline_mib` all survive (no direct unit tests on `compute_linux_kmd_baseline_mib`).
  - `L176` (`pid_val is None or pid_val < 0`): all `4` mutations (`swap`, `del_0`, `del_1`, `<` -> `<=`) survive (no negative PID, `pid=0`, or non-numeric PID test).
  - `L144` (`indent == 0 and stripped.startswith('GPU ')`): `del_1` survives.
  - `L133` (`current.get('pid') is None or not current.get('type')`), `L189` (`val.strip() or None`), `L213` (`proc.get('type') or ''`): missing blank `Name` and `{"type": None}` / missing-`"type"` unit tests.
- **`src/ml_os/stamp_run.py` (`21/29` killed, `8` survived):**
  - `L305` (`is_verified_linux_kmd_baseline`): deleting `isinstance(graphics_procs, list)`, `type(max_linux_kmd_baseline_mib) is int`, or `max_linux_kmd_baseline_mib >= 0` all survive, plus `L310` (`>= 0` -> `> 0`) survives (no `max_linux_kmd_baseline_mib=0` / `-1` / `True` tests).
  - `L297` (`isinstance(graphics_procs, list) and len(graphics_procs) > 0`): `del_0` survives (no `graphics_processes=None` test).
  - `L303` (`type(desktop_mib) is int`) & `L329` (`type(end_compute) is int` -> `is not int`!): survive (no `LINGERING_COMPUTE_VRAM_NONZERO` regression test in `tests/test_gpu_lease_and_stamp_run.py`!).

---

## 4. Quick Triage of `Foundation-0/aletheia#52` (`Track S38` Post-Merge Follow-Ups)

Read-only check of **`Foundation-0/aletheia#52`** (opened `2026-11-24T08:24Z` by `@zero-aska`, `0` comments, triaged from review `6035473460` on merged `#37` `cfbf4d8`):
- **Already Closed by Merged `#50`:** Item `#4` (evidence-track test & certificate CI).
- **Clean, Crisp, Dispatchable Follow-Up PR (`7` Remaining Items — All Report/Doc/Test Scope, `0` Core Math Rewrites Required):**
  1. **Report Claim Narrowing (`evidence/track-s38-silq-nested-boundary-calculus/`):**
     - **Item `#1`:** Narrow Pillar 3 `"dual faces of the same boundary map"` (drop Deutsch–Jozsa `Silq forget(H)` claim rejected by its own checker and drop undefined `"Portal 35"` reference).
     - **Item `#2`:** Drop/scope Pillar 4 `"nested-simulation separation ... requires 2^n"` (respect Gottesman–Knill poly-space simulability of Clifford/Bell/GHZ circuits; scope strictly to the tabulated `1 < n` table).
     - **Item `#7`:** Fix the 9-gate list to name **`CZ`** (not `I`) matching the code.
     - **Item `#8`:** Describe the 7-op dict IR honestly as a toy IR modelled on Silq's annotations (and either fix `CZ` `const`-control & `!B` subtyping or explicitly document its 7-op subset scope).
  2. **Novelty & Reproducibility Hygiene:**
     - **Item `#3`:** Downgrade/replace hard-coded `N1` novelty tag in the validator with honest prior-art attribution (Kliuchnikov–Maslov–Mosca 2013; Giles–Selinger 2013; Silq PLDI 2020) and `N2` classification where appropriate (aligned with newly merged `aletheia#49`).
     - **Item `#5`:** Fix Test 98 non-daemon `renameat2` swapper thread hang on failed `renameat2` + align skip note with `#39` (honest platform scope instead of unconditional `>= 500 swaps`).
     - **Item `#6`:** Remove uncited `"BoolOp sweep 131/131"` / `"fuzzer 77/77"` text from the report OR include runnable scripts reproducing them.
- **Recommendation:** Dispatch a single focused builder PR on `Foundation-0/aletheia` (`fix/issue52-track-s38-followups` off `e750006f`, updating the certificate SHA if `N1` label changes inside the validator, verified against `#50`'s live evidence-track CI!).

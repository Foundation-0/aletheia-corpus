# External Pre-PR Cross-Family Audit — `Moissanite-Labs/holosphere` PR #2 (`AUDIT-HOLOSPHERE-PR2-EXT`)

- **Date (UTC/CDT):** `2026-11-26` (`2026-11-25` local CDT)
- **Target Repo & Branch:** `Moissanite-Labs/holosphere` (`feat/holosphere-v2-convergence-s117-razor-barrington` @ `a2ce21493a7a60cae162ee80d3ef9ff8db2c1bc4`, off `origin/main` @ `42acf10c42a7`; `26` files `+10,469/-13`, `DCO=1`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Router / Constraints:** `@council-router` (`SOP-11` zero-model-pollution external prompts; strict CPU-only `CUDA_VISIBLE_DEVICES=""` `PYTHONDONTWRITEBYTECODE=1`; read-only on target repo; `70/70` `PRE == POST SHA-256 OK`; `DIRTY_COUNT=0`; `0` GPU launches; `0` `/dev/video*` or `/dev/snd/*` opens)
- **External Provenance Cohort:**
  1. **Anthropic `claude 2.1.332`:** `claude_holo.md` (`4,676 B`, `RC=0`, Verdict: **`NEEDS_FIX`**) — Lean `4.36.0` verifier/tests, build/CI/packaging consistency, theorem counts & SPDX scans.
  2. **Mistral `vibe 3.1.4` (`--model zai-glm-5-3`, unified session `82379e11-e2c2-6031-e401-7699d1d27cef`):** Initial run hit `VIBE_HOLO_RC=3 turn_limit`; cleanly resumed via `--resume ... --enabled-tools bash --enabled-tools read_file` -> `vibe_holo_resumed.md` (`8,644 B`, `RC=0`, Verdict: **`NEEDS_FIX`**) — Python/PyTorch math (`barrington_su2.py`, `bridges.py`, `chunk32_ops.py`, `telemetry.py`, `errors.py`), receipt verifiers, AST invariants, & CPU tests.
  3. **xAI `grok 1.0.92` (`-m grok-4.7-build-fast`, session `01a215ec-876a-7d80-92ed-b8f6e0fce354`):** Initial run hit `GROK_HOLO_RC=1 max turns`; cleanly resumed via `-r 01a215ec-876a-7d80-92ed-b8f6e0fce354 --disallowed-tools search_replace` -> `grok_holo_resumed.md` (`4,151 B`, `RC=0`, Verdict: **`PASS`**) — `sm_86` `.cu` compilation, `ptxas`/`cuobjdump -sass` receipt parity, SMEM/one-warp `gS` aliasing, & `razor_abi_4byte_sys.h` C11/C++17 UBSan.

---

## Overall Verdict: **`NEEDS_FIX`** (Hold PR #2 Open/Ready Push Until `B1`–`B5` Land!)

Core math, formal Lean proofs (**`51/51`** theorems across `5` pure-`Init` modules on Lean `4.36.0`), CUDA kernels (**`40/40`** `0 B`-spill kernels across `3` `.cu` TUs; **`0`** `cudaMemcpy`), Razor ABI C11/C++17 UBSan, CPU `tests/run_all.py` (**`29/29 OK ×3 -I`**, `DEVOPENS=0 ×3`), and `aletheia audit-check` (**`PASS`** across `70` files) are **solid**. However, cross-family review + local deterministic reproduction & mutation auditing surfaced **`5` real actionable blockers (`B1`–`B5`)** that must be closed before pushing `PR #2`:

---

## Converged & Locally Reproduced Blockers (`B1`–`B5`)

### `B1` (HIGH) — `lean/verify_holosphere_lean.py` Scrubbed Env Fails Under Synthetic `$HOME`
- **Location:** `lean/verify_holosphere_lean.py:43,364-366,404-410,456-462`; `lean/test_holosphere_lean_r5.py:721`
- **Root Cause:** `_SAFE_LEAN_ENV_KEYS` keeps only `{"PATH", "HOME", "LANG", "LC_ALL", "TMPDIR", "USER", "TERM"}`, dropping `ELAN_HOME`. Because `resolve_lean_binary()` finds `elan`'s proxy `lean` binary, running in a scrubbed env with synthetic `HOME` (`env -i PATH="$ELAN_HOME/bin:/usr/bin:/bin" ELAN_HOME="..." HOME="/nonexistent" /usr/bin/python3 -I -B lean/verify_holosphere_lean.py --verify-all-lean --json`) cannot resolve the toolchain and exits **`RC=2`** with misleading **`ERROR LEAN_VERSION_MISMATCH: [LEAN_VERSION_MISMATCH] lean --version failed`** (`test_holosphere_lean_r5.py:721` passes only because it inherits the caller's real `$HOME`).
- **Local Repro Proof:**
  - `HOME=/nonexistent` (with valid `ELAN_HOME`): `VERIFY_ALL_FAKE_HOME_RC=2` (`ERROR LEAN_VERSION_MISMATCH: [LEAN_VERSION_MISMATCH] lean --version failed`).
  - Real `$HOME`: `VERIFY_ALL_REAL_HOME_RC=0` (`Lean 4.36.0`, `modules_verified: 5`, `total_theorems_verified: 51`).
- **Required Fix:** Resolve the concrete toolchain binary before scrubbing (or allow `ELAN_HOME` through while still stripping `ELAN_TOOLCHAIN`, `LEAN_PATH`, `LD_*`, `DYLD_*` so `test_holosphere_lean_r5.py:328-332` poison tests remain green), and add a synthetic-`HOME` + valid-`ELAN_HOME` regression test to `lean/test_holosphere_lean_r5.py`.

### `B2` (MEDIUM) — PTXAS Receipt Verifiers Vulnerable to Duplicate-Symbol Substitution & Untyped JSON/Key Errors
- **Location:** `holosphere/chunk32_ops.py:232-302` (`verify_s117_ptxas_receipt`, `verify_v3_frontier_ptxas_receipt`); `tests/test_s117_chunk32_and_h256.py:76-94`
- **Root Cause:** Both verifiers check `len(kernels)` (`11` / `2`) and per-row `spill_* == 0`, plus `cu_sha256`, **without enforcing distinct kernel `symbol` names or expected symbol-set coverage**. Furthermore, `json.loads(...)` / missing `isinstance(rec, dict)` / unguarded `rec["zero_spill_kernels"]` leak raw `json.JSONDecodeError`, `AttributeError`, or `KeyError` instead of typed `HoloSphereError` (`PTXAS_*`), and `tests/test_s117_chunk32_and_h256.py` has **0** negative tamper controls exercising `verify_v3_frontier_ptxas_receipt()`.
- **Local Repro Proof (clean `/dev/shm` sandbox):**
  - Duplicating `kernels[0]` `2x` -> `verify_v3_frontier_ptxas_receipt()` returns `PASS` (`F1_V3_DUP_BYPASS: 2 2 28`).
  - Duplicating `kernels[0]` `11x` -> `verify_s117_ptxas_receipt()` returns `PASS` (`F1_S117_DUP_BYPASS: 11 11`).
  - Omitting `zero_spill_kernels` -> raw `KeyError` (`isinstance(..., HoloSphereError) == False`); `[]` JSON -> raw `AttributeError`; malformed `{bad` -> raw `json.JSONDecodeError`.
- **Required Fix:** Enforce exact distinct expected symbol sets on both receipts (`len == 11` / `len == 2` AND `set(symbols) == EXPECTED_..._SYMBOLS`), validate `isinstance(rec, dict)` and `zero_spill_kernels == len(kernels)` safely, convert `json.JSONDecodeError` via `require_ok(..., code="PTXAS_BAD_JSON")`, and add tamper + duplicate-row tests for both verifiers in `tests/test_s117_chunk32_and_h256.py`.

### `B3` (MEDIUM-LOW) — Untyped `ZeroDivisionError` / Non-Finite Acceptance in `chunk32_holosphere_layer` & Large-Int `OverflowError` in `build_step_telemetry`
- **Location:** `holosphere/chunk32_ops.py:607-656,672`; `holosphere/telemetry.py:277`
- **Root Cause & Local Repro Proof:**
  1. `chunk32_holosphere_layer(..., chunk_size=0)` -> raw `ZeroDivisionError` at `seq_len % chunk_size` (`chunk32_ops.py:621`) instead of typed `HoloSphereError(..., code="BAD_CHUNK")` (and negative `chunk_size` isn't blocked); `_op_chunk32_fwd_fake:672` has the same division.
  2. `chunk32_holosphere_layer(..., cayley_t=float("nan"), gamma=float("inf"), eps=-0.5)` silently executes and returns non-finite `y` & `S_end` (`F3_NONFINITE: False False`).
  3. `telemetry.build_step_telemetry(step_idx=1, seq_len=1, batch_size=10**400, ...)` hits raw `OverflowError` on `tokens = float(bsz * slen)` at `telemetry.py:277` instead of typed `HoloSphereError` (`_require_finite_float` at `:47-51` catches `OverflowError`, but line `:277` bypasses it).
- **Required Fix:** Add explicit `require_ok(isinstance(chunk_size, int) and not isinstance(chunk_size, bool) and chunk_size > 0, ..., code="BAD_CHUNK")`, finite parameter + `eps > 0` gates in `_op_chunk32_fwd` / `chunk32_holosphere_layer`, and catch `OverflowError` on `float(bsz * slen)` via `require_ok(False, ..., code="TEL_TOKENS")` (or compute safely within `_require_finite_float`).

### `B4` (MEDIUM) — Low `aletheia mutate` Guard Kill Rates (`R5` Negative/Boundary Test Coverage Gaps)
- **Measured Local `aletheia mutate --guards require_ok --workers 8` Results (`truncated=False` across all 4 PR #2 runtime modules):**
  - `holosphere/telemetry.py` (`test_telemetry_cayley_vardepth.py ... test_02_silisense_telemetry_boundary_pure_stdlib_and_fail_closed`): **`11 / 41 (26.83%, survived=30)`** — missing R5 boundary/negative coverage in `test_02` for `step_idx` (`0`/`-1`), `seq_len` (`1`/`0`), `batch_size` (`1`/`0`), `r_loops` (`1`/`0`), `step_ms` (`0`/`-1`), `tok_per_sec` (`0`/`-1`), `norm_drift_max` (`0`/`-1`), `microbatch_size` (`1`/`0`), `cooldown` (`MAX_COOLDOWN_MS`/`-1`), `r_loops_override` (`1`/`0`), invalid `block_t` on telemetry, wrong `schema`, non-Mapping `from_dict`, and extra `StepTelemetry.from_dict` keys.
  - `holosphere/chunk32_ops.py` (`tests/test_s117_chunk32_and_h256.py`): **`18 / 57 (31.58%, survived=39)`** — all `verify_v3_frontier_ptxas_receipt()` guards (`M039`–`M046`), missing-file checks, `d_model in (256, 512)`, and `chunk32_holosphere_layer` `BAD_SEQ_SHAPE` (`M050`) survived due to zero negative test controls.
  - `holosphere/barrington_su2.py` (`tests/test_barrington_and_bridges_r5.py`): **`17 / 61 (27.87%, survived=44)`** — DAG wire bounds (`add_not`/`add_and`/`set_outputs`), `eval_boolean` bit checks, and internal validator assertions lacked R5 negative tests.
  - `holosphere/bridges.py` (`tests/test_barrington_and_bridges_r5.py`): **`11 / 27 (40.74%, survived=16)`**.
- **Required Fix:** Expand `R5` negative + exact-boundary unit tests in `tests/test_telemetry_cayley_vardepth.py`, `tests/test_s117_chunk32_and_h256.py`, and `tests/test_barrington_and_bridges_r5.py` so `aletheia mutate --guards require_ok` cleanly kills all reachable boundary/refusal guards (while verifying external vs self-test guard separation).

### `B5` (LOW) — Stale Theorem Counts (`36` / `49` / `4` Modules Instead of `51` / `5` Modules) & CI Lean Skip Visibility
- **Location:** `Makefile:12`, `lean/verify_holosphere_lean.py:78,499`, `.github/workflows/ci.yml:38-48`
- **Verified Stale Strings:**
  - `Makefile:12`: says `(36 theorems, 0 sorryAx)` -> update to `51 theorems` across `5` pure-`Init` modules.
  - `lean/verify_holosphere_lean.py:78`: says `(#37-#48 -> 49/49 total public theorems)` -> update to `#37-#50 -> 51/51`.
  - `lean/verify_holosphere_lean.py:499`: says `Verify all 4 pure-Init Lean 4.36.0 modules (49/49 ...)` -> update to `5` modules (`51/51`).
  - `.github/workflows/ci.yml:38-48`: `ubuntu-latest` has no `lean` binary, silently printing skip fallback instead of running Lean `v4.36.0` (either install pinned `leanprover/lean4:v4.36.0` in CI or write explicit `$GITHUB_STEP_SUMMARY` skip telemetry).

### Non-Blocking Nits (`N1`–`N4`)
- `N1`: `barrington_su2.py:54-66,151` & `bridges.py:64-75`: `Q5(float('inf'))` / `Q5(10**400).to_float()` raise `OverflowError` (`F8`), `estimate_t8192_vram_budget(batch=True)` accepts bool-as-int (`F7`), `estimate_t8192_vram_budget(batch=10**400)` raises `OverflowError`.
- `N2`: `bridges.py:744-756`: `holonomy_scalar_block_q5((Q5_ONE,))` accepts short `delta_u` tuple without `len(delta_u) == 4` arity check.
- `N3`: `bridges.py:104-106` / `barrington_su2.py:395`: `bent4_quad_f2(True)` accepts `bool` as `int`.
- `N4` (Untouched `origin/main` `.cu` FYI): `holosphere/kernels/csrc/su2_holonomy_scan_sm86.cu:23` (not modified in PR #2) has a trailing `\` inside a `//` comment line causing `-Werror=comment` failure (`SU2_WERROR_RC=1`) if compiled with `-Xcompiler -Wall,-Wextra,-Werror`, though it compiles cleanly (`27/27` kernels `0 B` spills) under `make cuda-build` (no `-Werror`). Both PR #2 `.cu` files pass strict `-Xcompiler -Wall,-Wextra,-Werror` cleanly.

---

## Verified Green Checks (`a2ce21493a7a`)

| Check | Scope / Config | Observed Result |
|---|---|---|
| Lean `--check --json` | `env -i` scrubbed (`ELAN_HOME`) | **`RC=0`**, `status: OK`, `full_replay: true`, cert `94c60c74...`, payload `7184a42d...` |
| Lean `--verify-all-lean --json` | `env -i` w/ real `$HOME` vs `/nonexistent` | Real `$HOME`: **`RC=0`, `5/5` modules, `51/51` theorems** (`36/5/5/3/2`); fake `$HOME`: **`RC=2`** (`B1`) |
| `lean/test_holosphere_lean_r5.py` | Stock `/usr/bin/python3 -I -B` | **`15/15 OK`** |
| `tests/test_barrington_and_bridges_r5.py` | `/usr/bin/python3` `-I -B`, `-I -O -B`, `-I -B -W error` | **`2/2 OK ×3 -I`** |
| `tests/test_s117_chunk32_and_h256.py` | Stock `/usr/bin/python3` `×3 -I` | **`OK (skipped=1) ×3 -I`** (pure stdlib passed; GPU/Torch test skipped cleanly) |
| `tests/run_all.py` (CPU `.venv`, `×3 -I`) | `CUDA_VISIBLE_DEVICES=""` + `open` spy | **`29/29 OK ×3 -I`**, `summary_sha256: feba1e0b76a47e3f33b69326bde5509db5a22ba63bbec37896215b1eae93d142`, **`DEVOPENS = 0 ×3`** |
| `nvcc -O3 -std=c++17 -arch=sm_86 -Xptxas -v` | PR #2 `.cu` (`-Werror`) + baseline `su2` (no `-Werror`) | **`40/40` kernels (`11 + 2 + 27`) `0 B` stack & `0 B` spill**; PR #2 `.cu` `0` warnings; `cudaMemcpy=0` |
| `cuobjdump -sass` & SMEM / `gS` inspection | External GPU/PTX audit (`grok_holo_resumed.md`) | `holosphere_v3_frontier_sm86.cu` (`61173b2c...`) & `holosphere_h256_chunk32_sm86.cu` (`ade82cc9...`) match receipt `HMMA.16816=28`, `IDP.4A=24/16`, `IMMA.16832=6`, `RED_SYS=1/2`, `MEMBAR_SYS=1/2`, `LDL/STL/MEMBAR_GL=0` |
| `include/razor_abi_4byte_sys.h` C11/C++17 | `gcc -std=c11` & `g++ -std=c++17` `-Wall -Wextra -Werror -pedantic -fsanitize=undefined` | **`HOLO_ABI_UBSAN_OK sizeof=64 align=16`** (`Apache-2.0` SPDX, `_MSC_VER <intrin.h>` + `_ReadWriteBarrier`) |
| `aletheia audit-check` | `--strict-ancestors --safety-scan --strict-unseeded` | **`PASS`** (`files=70, py=44, json=3, crlf=0, pycache=0, leak=0, bare_assert=0, unseeded=0, safety=0, ancestors=0`) |
| PR #2 AST `Assert` count | All `11` PR #2 Python files | **`PR2_PY_AST_ASSERT_COUNT: 0`** |
| Repo Integrity | `pre_sha256.txt` & `git status` | **`70/70` `POST_SHA256 == PRE_SHA256 OK`**, `DIRTY_COUNT=0` |

# External Pre-PR Delta Audit — `Moissanite-Labs/weft` (`feat/weft-geosphere-pi16-rollback-and-spec8-lean @ 5843ff0c`)

- **Audit Scope & Role:** SOP-11 read-only external verification & red-team delta audit following [`AUDIT-WEFT-S111-EXT.md`](AUDIT-WEFT-S111-EXT.md) (`e865b170` -> `5843ff0c`, verifying closure of `B1`–`B5`).
- **Repository & Commit:** `Moissanite-Labs/weft` (`isPrivate: false`, no push performed)
  - Branch / Commit: `feat/weft-geosphere-pi16-rollback-and-spec8-lean @ 5843ff0c7229984d34fd7568e9ad9c6419463485` (`+1` DCO commit off `origin/main @ 6c7b5c6185a2fd9202ed4477485c459c8d9e9dc5`, `4` files `+2,229/-0`)
  - Repo Gates & Cleanliness: `BASE=origin/main HEAD=HEAD ./.github/scripts/check-dco.sh -> RC=0`, `scripts/check_lanes.py -> RC=0`, `scripts/check_links.py -> 199 links OK`, `git merge-tree --write-tree origin/main HEAD -> RC=0`, `279/279` `PRE == POST SHA-256 OK`, `DIRTY_COUNT=0`.
- **External & Local Provenance (SOP-11 Zero-Model-Pollution Prompts):**
  - External Forensic Reviewer: `claude 2.1.332` (`--strict-mcp-config --tools Read,Grep,Glob,Bash --permission-mode dontAsk --effort medium`, `timeout 320`, `RC=0`, `3,116 B` -> **`NEEDS_FIX`** `Low`)
  - External Adversarial Red-Team Reviewer: `vibe 3.1.4 --model zai-glm-5-3-flash` (session `93d209ed-a797-3002-9236-2a4babcea589`, `RC=0` on resume, `8,105 B` -> **`NEEDS_FIX`** `2 Medium, 4 Low`)
  - Local Verification Harness (`@council-router`): `aletheia-gpu/bin/python -m unittest discover -s weft/runtime/plasm` (`66` tests), 3-mode `-I` determinism + `DEVOPENS=0 ×3`, `env -i HOME=/nonexistent` elan-proxy (`RC=0` & `7/7 OK`), absent-Lean (`OK (skipped=1)`), `aletheia audit-check` (`4` files, `2/2` R4), **`79/79 = 100.0%`** `aletheia mutate --guards require_ok --workers 8`, and live reproduction of `D1`–`D3`.
- **Locked Verdict:** **`NEEDS_FIX`** (All prior `B1`–`B5` security blockers closed cleanly; hold Ready PR only for a surgical `10`-line typed-contract fix closing `D1`–`D3` so raw `TypeError`/`OSError` tracebacks cannot leak on malformed schema/override inputs).

---

## 1. Prior `B1`–`B5` & Baseline Gate Closure (`5843ff0c`)

- **`B1` Closed (`env -i` Elan Proxy & Absent-Lean CI):**
  - `env -i PATH="$HOME/.elan/bin:/usr/bin:/bin" HOME=/nonexistent LEAN_PATH=/tmp/poison ELAN_TOOLCHAIN=poison` via `pi16_spec8_lean_bridge.py --mode live-lean --no-timings` -> **`RC=0` (`PASS`, `7/7` goals, `64` branches, `r12_lean_path_scrubbed=true`, `payload_sha256=ed41c8c44950fcae639fef1a2ba35a9de6e54f83a6bf3e1377da4e71b7abcd26`)**; `test_pi16_spec8_lean_bridge.py` under that same `env -i` elan proxy -> **`7/7 OK` (`0` skips)**; absent-Lean `PATH=/usr/bin:/bin HOME=/nonexistent` -> **`OK (skipped=1)`**. Hostile `LEAN_PATH`/`ELAN_HOME`/`ELAN_TOOLCHAIN`/`LD_PRELOAD` scrubbed, failing `--version` captures stderr in `LEAN_VERSION_BAD`.
- **`B2` Closed (`rollback_16b` Poisoned `s_prefix_snapshot`):** NaN, `±inf`, `1e39`, `10**400`, `bool`, `bytes`, `str`, `dict`, malformed row/col lengths even with recomputed valid SHA-256 all fail closed (`CKPT_PREFIX_NONFINITE` / shape error) leaving `state_sha256()` bit-identical.
- **`B3` Closed (Numeric & Shape Poisoning in Arena):** Missing keys, wrong branch/dim lengths, `xt` out-of-range/float/bool/string, `sc`/`ek`/`w` non-finite/bool/`1e308`/`10**400`, and `1e30 × 1e30 -> inf` overflow fail closed with `state_sha256()` untouched.
- **`B4` Closed (`speculative_perturb_and_rollback_16b` Atomicity):** Tampered `CKPT_SHA_MISMATCH` (`B4_TAMPER_SHA: CKPT_SHA_MISMATCH INTACT= True`), `CKPT_PREFIX_NONFINITE`, and `SPEC_PERTURB_ZERO` restore original state cleanly (`state_sha256() == pre_sha`).
- **`B5` Closed (Scalar Overflow / Type Confusion):** `pack_pi_t0_16b([10**400,...])` (`PI_T0_NONFINITE`), `cayley_su2(1e308,...)` (`NON_FINITE_OMEGA`), `compute_state_bytes_saved(d_model=10**400)` (`KV_BYTES_OVERFLOW`), `commit_winning_branch(..., win_len=2.5)` (`BAD_WIN_LEN`), `b_win=False` (`BAD_B_WIN`), `pack_pi_t0_16b([b"1",...])` (`PI_T0_NONFINITE`), and `Lean4R12SandboxOracle(timeout_s=True)` (`BAD_TIMEOUT`) all raise `WeftHolonomyError`.
- **CI, R4, R5 & Mutation:** `66` `plasm` tests (`OK (skipped=1)` macOS-only `test_mps_baseline`), 3-mode `-I` determinism (`4842a01902f70fe0cf15ee353da14d6b1d91137bf4c9ee0eefff1df3a47cb26a` ×3, `DEVOPENS=0 ×3`), `aletheia audit-check` **`PASS`** (`4` files, `2/2` R4 `PASS`, `0` findings), **`aletheia mutate` `79/79 = 100.0%`** (`survived=0`, `truncated=False`).

---

## 2. Newly Surfaced & Locally Reproduced Edge Contract Findings (`D1`–`D3`)

1. **`D1` (`MEDIUM`) — Non-sequence container/leaf leaks inside `_validate_spec8_branch_arena` (`pi16_spec8_lean_bridge.py:315-359`):**
   - **Live Reproduction:** Setting `arena["w_8x8"][3][1][2] = 7` raised raw **`TypeError: object of type 'int' has no len()`** at `:356` (`len(triple) == 3`) before reaching a typed guard; similarly, an int-keyed `dict` `{0: ..., ..., 7: ...}` passed `len(xt_all) == 8` and integer indexing cleanly (`DICT_XT: COMMITTED`!).
   - **Fix:** Assert `isinstance(seq, (list, tuple))` (not `dict`/`set`/`str`/`bytes`) at each nested level of `_validate_spec8_branch_arena` via `require_ok(..., "ARENA_SHAPE_BAD", ...)` so non-list/non-sized elements raise typed `WeftHolonomyError`.
2. **`D2` (`MEDIUM`) — Raw `TypeError` on non-`str`/`PathLike` `lean_bin` (`pi16_spec8_lean_bridge.py:747-810,857-861`):**
   - **Live Reproduction:** `Lean4R12SandboxOracle(lean_bin=5)` crashed with **`TypeError: argument should be a str or an os.PathLike object`** inside `Path(candidate)` (`:756`) rather than `WeftHolonomyError("BAD_LEAN_BIN", ...)`.
   - **Fix:** Validate `isinstance(candidate, (str, os.PathLike))` before constructing `Path(candidate)`.
3. **`D3` (`LOW`) — Uncaught `OSError` (`ENOEXEC`) / `TimeoutExpired` on `WEFT_LEAN_BIN` (`pi16_spec8_lean_bridge.py:763,864,1271`):**
   - **Live Reproduction:** Pointing `WEFT_LEAN_BIN` at an executable file lacking a valid ELF header/shebang caused `main(["--mode", "live-lean"])` to exit with uncaught **`OSError: [Errno 8] Exec format error`** (`RC=1` traceback) instead of typed `WeftHolonomyError("LEAN_VERSION_BAD", ...)` (`RC=2`).
   - **Fix:** Wrap both `--print-prefix` (`:763`) and `--version` (`:864`) `subprocess.run` calls cleanly in `except (OSError, subprocess.SubprocessError) as exc:` raising `WeftHolonomyError("LEAN_VERSION_BAD", ...)`.
4. **Non-Blocking Info Notes:** `rollback_16b` (`:425-466`) accepts zero/non-unit quaternion packets if recomputed with valid SHA-256 (downstream `commit_winning_branch` still fails closed on zero norm via `ZERO_OR_NONFINITE_SPINOR`); optional unit-norm guard can be added if desired.

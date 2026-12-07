# External Pre-PR Adversarial & Forensic Audit — `Moissanite-Labs/weft` (`feat/weft-s111-pi16-spec8-lean-bridge @ e865b170`)

- **Audit Scope & Role:** SOP-11 read-only external verification & red-team audit of staged Weft-Geosphere `16 B` $\Pi_{t_0}$ holonomy rollback & `Spec8 × Lean 4.36.0` micro-prover bridge prior to opening PR.
- **Repository & Commit:** `Moissanite-Labs/weft` (`isPrivate: false`, no push performed)
  - Branch / Commit: `feat/weft-s111-pi16-spec8-lean-bridge @ e865b17028e7f5f2cc102707455646c4ecb423f8` (`+1` DCO commit off `origin/main @ 6c7b5c61`, `4` additive files under `weft/runtime/plasm/geosphere_rollback/`, `+1,831/-0`)
  - Repo Gates & Cleanliness: `BASE=origin/main HEAD=HEAD ./.github/scripts/check-dco.sh -> RC=0`, `scripts/check_lanes.py -> RC=0`, `scripts/check_links.py -> 199 links OK`, `git merge-tree --write-tree origin/main HEAD -> RC=0`, `279/279` `PRE == POST SHA-256 OK`, `DIRTY_COUNT=0`.
- **External & Local Provenance (SOP-11 Zero-Model-Pollution Prompts):**
  - External Grk-Proof Forensic Reviewer: `claude 2.1.332` (`--strict-mcp-config --tools Read,Grep,Glob,Bash --permission-mode dontAsk --effort medium`, `timeout 360`, `RC=0`, `6,171 B` -> **`NEEDS_FIX`**)
  - External Adversarial Red-Team Reviewer: `vibe 3.1.4 --model zai-glm-5-3-flash` (session `433e66f9-0ea4-1674-747b-6a6431b0f07c`, `RC=0` on 1-turn resume emit, `7,218 B` -> **`NEEDS_FIX`**)
  - Local Verification Harness (`@council-router`): `aletheia-gpu/bin/python -m unittest discover -s weft/runtime/plasm` (`66` tests), 3-mode `-I` determinism & `runpy` `DEVOPENS` spy, `aletheia audit-check`, `aletheia mutate --guards require_ok --workers 8` (`58/58 = 100.0%`), and live in-memory reproduction of `B1`–`B5`.
- **Locked Verdict:** **`NEEDS_FIX`** — Hold Ready PR until blockers **`B1`–`B5`** below are fixed and re-audited.

---

## 1. Passing Baseline Gates (`e865b170`)

- **DCO, Lanes, Links & Mergeability:** `check-dco.sh` (`BASE=origin/main HEAD=HEAD`), `check_lanes.py`, `check_links.py` (`199` links), and `git merge-tree --write-tree origin/main HEAD` all exited `0` (fast-forward).
- **Wider `plasm` CI Suite:** Repo CI virtualenv (`aletheia-gpu/bin/python -B -m unittest discover -s weft/runtime/plasm -p 'test_*.py'`) -> `66` tests run (`OK`, `skipped=1` on live-Lean under ambient elan/env fallback; standalone `test_pi16_spec8_lean_bridge.py` with resolved toolchain binary passes `7/7 OK` with `0` skips across `-I -B`, `-I -O -B`, and `-I -B -W error`).
- **3-Mode `-I` Determinism & Device Isolation:** `pi16_spec8_lean_bridge.py --mode deterministic` produces identical `stdout_sha256 = 87fd1500cf3ef2d942597e91289cd8b468c35423b1ef20646bfaaaf339a551d2` (`1,825 B`) and `payload_sha256 = 72aa948e...e3e9`; `test_pi16_spec8_lean_bridge.py` passes `7/7 OK ×3 -I` with `DEVOPENS=0 ×3`.
- **Mutation & Static Hygiene:** `aletheia audit-check weft/runtime/plasm/geosphere_rollback --strict-ancestors --safety-scan --strict-unseeded` -> **`PASS`** (`4` files, `2/2` R4 `PASS`, `0` findings); `aletheia mutate pi16_spec8_lean_bridge.py --guards require_ok --max-mutants 0` -> **`58 / 58 (100.0%, survived=0, truncated=False)`**.
- **R13b & Live Lean Core:** `~65` adversarial R13b filter probes (nested comments, `Char` escapes, `_root_.sorryAx`, `native_decide`, `decide + native`, `#eval`, `set_option`, multiline attrs) + `12+` `#print axioms` parser fuzz cases had `0` bypasses; when pointed at the direct toolchain binary via `ALETHEIA_LEAN_BIN`, live Lean 4.36.0 passes `7/7` pure-`Init` goals (`64` branches, `0.0` post-rollback drift, `r12_lean_path_scrubbed=true`).

---

## 2. Surfaced & Locally Reproduced Blockers (`B1`–`B5`)

1. **`B1` (`HIGH`, elan proxy failure under `env -i HOME=/nonexistent`):**
   - `pi16_spec8_lean_bridge.py:50, 582-633, 657-681` and `test_pi16_spec8_lean_bridge.py:577-579`: `scrubbed_r12_lean_env` omits `ELAN_HOME`, while `resolve_lean_binary` picks the `$HOME/.elan/bin/lean` proxy when `PATH` is set. Under `env -i PATH="$HOME/.elan/bin:/usr/bin:/bin" HOME="/nonexistent"`, `lean --version` fails with `RC=2` (`ERROR [LEAN_VERSION_BAD]:`) because elan tries to create `/nonexistent/.elan`. Worse, `lean_binary_available()` (`:636-651`) returns `False` so `test_pi16_spec8_lean_bridge.py:578` silently skips (`OK (skipped=1)`) even when Lean `4.36.0` is installed! Also contradicts `README.md:10` ("safe under `env -i`").
   - **Fix:** Resolve the real toolchain binary pre-scrub (e.g. `lean --print-prefix` -> `<prefix>/bin/lean`, or propagate a validated `ELAN_HOME` safely while still dropping `ELAN_TOOLCHAIN` / `LEAN_*` / `LD_*`), include `stderr` diagnostics on `LEAN_VERSION_BAD`, and check `WEFT_LEAN_BIN` (matching `ALETHEIA_LEAN_BIN` only if documented).
2. **`B2` (`HIGH`, Poisoned NaN/`±inf` `s_prefix_snapshot` accepted with recomputed SHA in `rollback_16b`):**
   - `pi16_spec8_lean_bridge.py:278-303`: `rollback_16b` calls `unpack_pi_t0_16b` on spinors, then constructs `restored_s = [list(row) for row in ckpt.s_prefix_snapshot]` without checking `math.isfinite` or numeric type (`not isinstance(v, bool)`), hashing IEEE NaN/`inf` bytes cleanly via `struct.pack("<f", val)` (`:263`).
   - **Live Reproduction:** Setting `ckpt.s_prefix_snapshot[0][0] = float("nan")` with a matching SHA returned `ROLLED_BACK_16B` with `post_rollback_s_drift = nan` and `math.isnan(eng.s_prefix[0][0]) == True`.
   - **Fix:** Strictly validate every `s_prefix` element (`isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(float(v))` + FP32 range via safe `f32`) in `rollback_16b` BEFORE updating state or hashing.
3. **`B3` (`HIGH`, Unvalidated NaN/`±inf`/malformed arena scalars in `causal_woodbury_s_pred` & `commit_winning_branch`):**
   - `pi16_spec8_lean_bridge.py:374-461`: Checks only `0 <= b_sel/b_win < SPEC8_BRANCHES` and `1 <= win_len <= SPEC8_BRANCHES`. Never checks arena scalar finiteness/types (`xt_8x8`, `sc_8x8`, `ek_8x8`, `w_8x8`).
   - **Live Reproduction:** Setting `arena["sc_8x8"][0][0] = float("nan")` returned `COMMITTED` and wrote `nan` into `eng.s_prefix[0][0]`.
   - **Fix:** Validate arena structure, dimensions, `int` bounds on indices (`not isinstance(v, bool)`), and finiteness/numeric types of `sc_8x8`, `ek_8x8`, `w_8x8`, `xt_8x8` before mutating `self.s_prefix` / `self.u_holonomy`.
4. **`B4` (`MEDIUM`, `speculative_perturb_and_rollback_16b` leaks corrupted state on failed rollback):**
   - `pi16_spec8_lean_bridge.py:463-482`: Mutates `self.u_holonomy` (`:472`) and `self.s_prefix[0][0]` (`:473`) **before** calling `self.rollback_16b(ckpt)` (`:480`). When `rollback_16b` rejects a bad SHA (`CKPT_SHA_MISMATCH`), its `prev_u`/`prev_s` snapshot (`:294-302`) restores the already-perturbed state instead of pre-perturbation state!
   - **Live Reproduction:** With corrupted `ckpt4.state_sha256`, `speculative_perturb_and_rollback_16b` raised `CKPT_SHA_MISMATCH` while `eng4.state_sha256() != pre_sha` was `True`.
   - **Fix:** Snapshot `pre_u`/`pre_s` BEFORE `:469` and restore on any failure (`except Exception:` rollback of speculative mutation).
5. **`B5` (`MEDIUM-LOW`, Uncaught `OverflowError`/`TypeError` + `bool`/`bytes` type confusion):**
   - `pi16_spec8_lean_bridge.py:104-105, 154-159, 174-217, 241-244, 417-418`:
     - **Live Reproduction:** `pack_pi_t0_16b([10**400, 0, 0, 0])`, `cayley_su2(1e308, 0, 0)`, and `compute_state_bytes_saved(d_model=10**400)` all raise raw `OverflowError`; `commit_winning_branch(..., b_win=0, win_len=2.5)` raises raw `TypeError`; `commit_winning_branch(..., b_win=False, win_len=True)` and `pack_pi_t0_16b([b"1", b"0", b"0", b"0"])` silently succeed.
   - **Fix:** Add safe `_finite_f32` / strict `_require_real` / `_require_strict_int` helpers rejecting `bool`/`bytes`/`str` and wrapping `OverflowError` into `WeftHolonomyError`, plus explicit negative `test_pi16_spec8_lean_bridge.py` tests covering `B1`–`B5` (keep `100.0%` mutate kill rate!).

---

## 3. Non-Blocking Notes

- **Info (`README.md:28-39`):** Embeds Track S111 RTX 3080 Zone-B experimental summary table in `weft` (passes `check_lanes.py`, coordinate lane policy preference with `@coordinator`).
- **Info (`pi16_spec8_lean_bridge.py:596-603`):** `ALETHEIA_LEAN_BIN` / mock-test env override should be clearly documented as a privileged operator setting.

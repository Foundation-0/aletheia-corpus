# Moissanite-Labs/weft S111 Delta2 Sign-Off Verification (`AUDIT-WEFT-S111-DELTA2`)

- **Date:** `2026-11-26`
- **Target Repository:** `Moissanite-Labs/weft` (`isPrivate == false` verified; staged clone read-only, `0` pushes)
- **Branch / Commit:** `feat/weft-geosphere-pi16-rollback-and-spec8-lean` @ `7a991e5682267b95559201e6af15783c967e090e` (`origin/main @ 6c7b5c61`, `1` squashed DCO commit ahead, `git merge-tree --write-tree origin/main HEAD == RC=0`, prior delta `5843ff0c7229984d34fd7568e9ad9c6419463485`)
- **Router Protocol:** `SOP-11` (`ZERO` model, vendor, tier, or CLI harness identity in delegated prompt; provenance recorded strictly in this persisted report & `verification/AUDIT_LOG.md`)
- **Final Verdict:** **`PASS`** (All `D1`–`D3` defects and spinor unit-norm validation fixes verified closed across independent external & local suites; **`75/75 = 100.0%`** `mutate`, `66/66` `plasm` tests, `7/7` unit tests `×3 -I` modes, `env -i HOME=/nonexistent` elan-proxy `RC=0`, absent-Lean `OK (skipped=1)`, `aletheia audit-check PASS`, `279/279 POST == PRE SHA-256`, `DIRTY=0`. Ready for Ready PR; `1` non-blocking `Low` hardening note documented below.)

---

## 1. Provenance & External Verification Cohort

| Slot | Model / CLI Harness | Mode / Invocation Constraints | Raw Result | Verdict |
|---|---|---|---|---|
| External Forensic Delta2 Verifier | `claude 2.1.332` | `--strict-mcp-config --add-dir /tmp --tools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit" --permission-mode dontAsk --effort medium --max-turns 12 --output-format text` | `3,706 B`, `RC=0` | **`PASS`** (`1` non-blocking `Low` note outside `D1`–`D3`) |
| Local Verification & Mutation Suite | `python3` `-I -B` / `-I -O -B` / `-I -B -W error`, `aletheia` `audit-check` & `mutate`, `weft` CI scripts | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`, `DEVOPENS=0` spy | All `0` failures (`75/75` mutants) | **`PASS`** |

---

## 2. Target File Checksums (`279/279 PRE == POST SHA-256`, `DIRTY=0`)

| File (`weft/runtime/plasm/geosphere_rollback/`) | Verified SHA-256 |
|---|---|
| `README.md` | `4d546626be573be2355223c3ce9e55b1000d7bdb4e9d2f6d7fe741d628818298` |
| `__init__.py` | `108616bd9cf39b657937303575990f51d1547e34cd651707d7eb20cdfd85a625` |
| `pi16_spec8_lean_bridge.py` | `7e79cb803cda2064bcd2c1d84e72bdfa11a8878e7b2d3218182fdb6344523b5f` |
| `test_pi16_spec8_lean_bridge.py` | `f577154e1e576ac8d6ab519fd53ec7299eaf26e4b087750a0f87f0c4a6a4d7d6` |

---

## 3. Closure of Prior Findings (`D1`–`D3` + Spinor Norm Boundary)

| Prior ID | Scope | Delta2 Observed Behavior | Status |
|---|---|---|---|
| **`D1`** | Nested `list`/`tuple` & `dict` validation on `w_8x8`, `xt_8x8`, `sc_8x8` | External adversarial probes (`w_8x8[0][0][0]=7`, `w_8x8[3][1][2]=7`, int-keyed `dict` in `xt_8x8`/`sc_8x8`) across `commit_winning_branch`, `causal_woodbury_s_pred`, and `speculative_perturb_and_rollback_16b` raise `WeftHolonomyError[ARENA_SHAPE_BAD]` whenever the malformed branch/depth is read (leaving `state_sha256` & `commits` untouched; zero raw `TypeError`, zero silent `dict` acceptance). | **CLOSED** |
| **`D2`** | Type/value validation in `Lean4R12SandboxOracle` | `lean_bin=5`, `""`, and `b"/bin/lean"` each raise `WeftHolonomyError[BAD_LEAN_BIN]` cleanly (zero raw `TypeError`/`ValueError`). | **CLOSED** |
| **`D3`** | `WEFT_LEAN_BIN` execution / timeout guards | `ENOEXEC` binary and hanging `--version` (`timeout_s=1`) under `main(["--mode", "live-lean"])` both exit cleanly with `RC=2` and `LEAN_VERSION_BAD` (`lean_binary_available == False`; zero raw `OSError`/`TimeoutExpired`). | **CLOSED** |
| **Spinor Guard** | `pack_pi_t0_16b` / `rollback_16b` unit norm | Rejects `(0,0,0,0)` and `(2,0,0,0)` with `PI_T0_NOT_UNIT_SPINOR` even with recomputed SHA-256 (leaving engine state intact); valid spinors `(1,0,0,0)`, `(1/2,1/2,1/2,1/2)`, `(0,0,0,1)`, `(0.6,0,0.8,0)` commit & roll back with `0.0` `u`/`s` drift. | **VERIFIED** |

### Non-Blocking Advisory Note (Outside `D1`–`D3`)
- **`N1` (`Low`, `weft/runtime/plasm/geosphere_rollback/pi16_spec8_lean_bridge.py:897-905`):** Inside `verify_branch_candidate`, `subprocess.run([self.lean_bin, "--stdin"], ..., timeout=self.timeout_s, check=False, env=self.env)` does not catch `OSError` or `subprocess.SubprocessError` (tested externally with a mock `WEFT_LEAN_BIN` that answers `--version` cleanly and then hangs on `--stdin`, letting `TimeoutExpired` escape). Because `--version` is already verified in `validate_lean_binary`, this requires a binary that succeeds on `--version` and subsequently hangs/fails on `--stdin`; non-blocking for merge, clean future hardening candidate.

---

## 4. Full Observed Execution Matrix

- **CI & Repo Hygiene Gates:**
  - `BASE=origin/main HEAD=HEAD ./.github/scripts/check-dco.sh`: `All commits are signed off.` (`RC=0`)
  - `check_lanes.py`: `lane check: no research records tracked in weft` (`RC=0`)
  - `check_links.py`: `Link check passed: 199 repo links resolve.` (`RC=0`)
  - `git merge-tree --write-tree origin/main HEAD`: clean (`RC=0`)
  - Full `weft/runtime/plasm` unittest discovery (`66` tests): `Ran 66 tests in 12.445s` -> `OK (skipped=1)`
- **3-Mode Python Isolation (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `--mode deterministic` SHA-256: `4842a01902f70fe0cf15ee353da14d6b1d91137bf4c9ee0eefff1df3a47cb26a` identical (`3/3`)
  - `test_pi16_spec8_lean_bridge.py`: `Ran 7 tests ... OK`, `WEFT_D2_TEST_RC=0`, `DEVOPENS=0` across all `3` modes (`6.849s`, `6.875s`, `7.795s`)
- **Hostile Scrubbed `env -i` Lean (`4.36.0`, commit `611c117bfaf7b7ae`) & Absent-Lean Simulation:**
  - `env -i PATH="$HOME/.elan/bin:/usr/bin:/bin" HOME=/nonexistent LEAN_PATH=/tmp/poison ELAN_TOOLCHAIN=poison` -> `--mode live-lean --no-timings`: `status="PASS"`, `goals_solved=7`, `goals_total=7`, `total_branches_verified=64`, `total_classical_choice_blocked=7`, `total_r13b_static_blocked=17`, `r12_lean_path_scrubbed=true`, `payload_sha256="ed41c8c44950fcae639fef1a2ba35a9de6e54f83a6bf3e1377da4e71b7abcd26"`, `G1`–`G5` axioms `["propext", "Quot.sound"]`, `G6`–`G7` `[]`, rollback `post_rollback_u_drift=0.0`, `post_rollback_s_drift=0.0`, `bit_exact_sha_restored=true`.
  - Absent Lean (`env -i PATH=/usr/bin:/bin HOME=/nonexistent`): `Ran 7 tests in 0.401s` -> `OK (skipped=1)`
- **Static Safety & Mutation Audit:**
  - `aletheia audit-check weft/runtime/plasm/geosphere_rollback --strict-ancestors --safety-scan --strict-unseeded`: `status="PASS"`, `passed=true`, `files_scanned=4`, `finding_count=0`, `leak_count=0` (`WEFT_D2_AUDIT_RC=0`)
  - `aletheia mutate pi16_spec8_lean_bridge.py --guards require_ok --max-mutants 0 --workers 8`: `verdict="PASS"`, `passed=true`, `null_mutant="passed"`, `truncated=false`, `total_mutants=75`, `killed=75`, `survived=0`, `kill_rate_pct=100.0` (`WEFT_D2_MUTATE_RC=0`)
- **Post-Audit Integrity:** `279/279 POST == PRE SHA-256`, `DIRTY_COUNT=0`.

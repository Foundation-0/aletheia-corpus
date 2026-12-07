# Cross-Architecture External Audit Report — `AUDIT-SILISENSE-S128-DELTA` (`Moissanite-Labs/silisense`, `feat/host-contention-control-sentinel @ eee65c07`)

- **Audit ID / Queue Item:** `AUDIT-SILISENSE-S128-DELTA` (`#3646`, delta follow-up to `#3581` `AUDIT-SILISENSE-S128-EXT`)
- **Repository / Branch / Commit:** `Moissanite-Labs/silisense` (`isPrivate == false` verified), branch `feat/host-contention-control-sentinel` at `eee65c07869607d0f6e8ff9a5e8357fa34b250ec` (`+1` DCO commit off `origin/main` at `b1914770e44dc9fc4a83827a1737f6b5af7177f8`, `5` files, `+2,380/-0`, `0` overlap with `origin/pr-6`)
- **Timestamp (UTC):** `2026-11-26T11:00:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `claude 2.1.332` (`--permission-mode dontAsk`, resumed session `7df7d3ee-e845-4e51-8d40-b30c4a0f7921`) — strict read-only isolated worktree snapshot (`28` files)
  2. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017 --auto-approve`, recovered session `f8786161-5753-75a3-3390-9dfbeb2abce7`) — strict read-only isolated worktree snapshot (`28` files)
  3. **Direct Router Verification:** Executed full `3`-mode `-I` suite (`24/24 ×3`), `142/142 ×2` `aletheia mutate`, `audit-check PASS`, `2/2 git merge-tree RC=0`, `5`-file SHA-256 verification, AND directly reproduced all `11` remaining `B1` energy-filter bypasses and `3` `B2` untyped threshold crashes on `eee65c07`.

---

## 1. Overall Verdict: **NEEDS_FIX** (`2` Hardening Blockers Remaining in `B1` & `B2`; Prior Named Payloads & All Executable Gates `PASS`)

Commit `eee65c078696` cleanly closed **every** specific bypass string/key listed in `AUDIT-SILISENSE-S128-EXT` (`#3581`), closed `A1`/`A3`/`A4` (`_ENV_REQUIRED_KEYS`/`_SUMMARY_REQUIRED_KEYS` strict equality, physical ranges, `gpu_status == "unavailable"` null/non-throttled parity, `n >= 3`, typed `BAD_JSON_PAYLOAD`, `sanitize_proc_name` whitespace-token split, hermetic `test_07`), and passed **all** executable CI/mutation gates (`24/24 ×3 -I`, `142/142 = 100.0%` mutate both modes, `audit-check PASS`, `2/2 merge-tree RC=0`).

However, deep adversarial testing converged on **`NEEDS_FIX`** due to **2 remaining fail-closed hardening defects (`B1-RESIDUAL` and `B2-CRASH`)**:
1. **`[BLOCKER B1-RESIDUAL]` Energy-policy normalization/tokenization/regex gaps (`silisense/contention.py:48-140, 212-252, 979-995`):** Both `bind_receipt_with_environment` AND end-to-end `json -> verify_bound_receipt` accept re-signed energy claims across `5` bypass classes (all directly reproduced live):
   - **Unicode combining diacritics:** NFKC folds `o` + `U+0301` -> `ó`, evading token sets (`metadata={"po\u0301wer": 45}` ACCEPTED).
   - **camelCase & run-together keys (`_FORBIDDEN_COMPACT_KEY_RE:128-130` lacks `power`/`energy`):** `avgPower`, `powerMw`, `powermw`, `energymj`, `pkgW`, `energyJ`, `totalEnergy`, `metric_name="avgPower"` ACCEPTED.
   - **Spelled-out SI-prefix units, delimiter layouts & relative claims (`_FORBIDDEN_ENERGY_VALUE_RE:131-139`):** `"45.2 kilowatts"`, `"45 milliwatts"`, `"12.5 kilojoules"`, `"45.2-W"`, `"45.2 [W]"`, `"W: 45.2"`, `"70% less energy"` ACCEPTED.
   - **Scalar values on allowlisted key names in `metadata`:** `metadata={"power_band": 45.2}` ACCEPTED without inspecting or pinning the leaf scalar type (`env.power_band` is validated, `metadata["power_band"]` is not).
2. **`[BLOCKER B2-CRASH]` Untyped `TypeError`/`ValueError` crash on malformed `thresholds` (`silisense/contention.py:254-285`):** `validate_contention_thresholds(thresholds)` converts `None -> DEFAULT_CONTENTION_THRESHOLDS` cleanly via `dict(...)` and converts a list-of-pairs or string via `dict(thresholds)` without requiring `type(thresholds) is dict`. Consequently, passing `environment["thresholds"] = None` (`null` in JSON) or `thresholds = [[k, v], ...]` passes `verify_environment_block(eb)` / `validate_contention_thresholds`, only to crash `bind_receipt_with_environment` (`:1009` `environment["thresholds"]["min_repeats"]`) or `verify_bound_receipt` with raw **`TypeError`** (`'NoneType' object is not subscriptable` / `list indices must be integers or slices, not str`), while `"abc"` raises raw **`ValueError`** instead of typed `SiliSenseValueError`.

---

## 2. Direct Adversarial Reproduction Matrix (`eee65c07`)

| Vector / Category | Direct Observation (`bind_receipt_with_environment` + `verify_bound_receipt` / `verify_environment_block`) | Verdict |
|---|---|:---:|
| **Prior named `#3581` `B1`/`A2` inputs** (`power_mw`, `avg_power`, `tdp_w`, `kwh`, `mwh_per_tok`, `energy_mj`, `energy_j`, `pkg_w`, `mJ.per.tok`, `"W"`, `"mW"`, `"45.2 W"`, `"p\u200bower"`, nested `tuple`/`set`/`frozenset`) | All **REJECTED** (`RECEIPT_ENERGY_POLICY` / `BAD_JSON_PAYLOAD`) | **CLOSED** |
| **Prior `#3581` `B2` threshold bounds & shopping** (`0/1`, `9/2`, floats, bools, `" 1/2"`, loosened `thresholds` `"4/1"` vs `"1/2"` comparison) | Bounds rejected (`THRESH_*`); loosened vs baseline gives distinct band digest -> `COMPARE_BAND_MISMATCH` / `STRATIFIED_UNCOMPARABLE` (`ratio_q=None`) | **CLOSED** |
| **Prior `#3581` `A1`/`A3`/`A4`** (`_ENV_REQUIRED_KEYS` / `_SUMMARY_REQUIRED_KEYS`, physical bounds, `gpu_status == "unavailable"`, `n >= 3`, `NaN`/`±Inf`, `sanitize_proc_name`, hermetic `test_07`) | All **PASS** (zero live `/proc`/`nvidia-smi`/`hyprctl` calls; `"firefox --profile /tmp/secret"` -> `"firefox"`) | **CLOSED** |
| **`[B1-1]` Combining diacritic (`{"po\u0301wer": 45}`)** | `BYPASS_ACCEPTED` end-to-end | **NEEDS_FIX** |
| **`[B1-2]` camelCase / compact (`avgPower`, `powerMw`, `powermw`, `energymj`)** | `BYPASS_ACCEPTED` end-to-end | **NEEDS_FIX** |
| **`[B1-3]` Spelled SI / layout / relative (`"45.2 kilowatts"`, `"45.2-W"`, `"45.2 [W]"`, `"W: 45.2"`, `"70% less energy"`)** | `BYPASS_ACCEPTED` end-to-end | **NEEDS_FIX** |
| **`[B1-4]` Metadata allowlisted key (`metadata={"power_band": 45.2}`)** | `BYPASS_ACCEPTED` end-to-end | **NEEDS_FIX** |
| **`[B2-CRASH]` `thresholds=None` / `[[k, v], ...]` / `"abc"`** | Raw **`TypeError`** (`NoneType` / `list indices`) & raw **`ValueError`** instead of typed `SiliSenseValueError` | **NEEDS_FIX** |

---

## 3. Executable Gates, SHA-256 & Merge-Tree Matrix (`eee65c07`)

| Gate | Command / Scope | Directly Observed Result |
|---|---|---|
| **Git Provenance & PR #6 Disjointness** | `HEAD` (`eee65c07`), `origin/main` (`b1914770`), `origin/pr-6` (`70b61eea`) | `+1` DCO (`Signed-off-by: shahid arifuddin`), `5` files `+2,380/-0`, `0` overlap with `origin/pr-6` |
| **Merge-Tree (`origin/main` & `origin/pr-6`)** | `git merge-tree --write-tree` | **2/2 RC=0**: `0b5ef2e4e3678976ebb8d892ba17912056bb6619` (`origin/main`) & `8f79bda4e58ef417c047fee8f4a97b7ccb3a39ec` (`origin/pr-6`) |
| **5-File SHA-256 Verification** | `README.md`, `HOST_CONTENTION_CONTROL.md`, `__init__.py`, `contention.py`, `test_contention_sentinel_r5.py` | All `5/5` match `#3646` digests byte-for-byte (`contention.py`: `3a2462777b28c1aea5d1d12aba8511828d393170511f8dd3ff27972b30bf4509`) |
| **3-Mode Isolated Suite (`tests/run_all.py`)** | `-I -B`, `-I -O -B`, `-I -B -W error` | **`24/24 PASS, skipped=0` ×3**, bit-identical `summary_sha256: 4bb184148e334be371f8d428e421fe73ce71b529e888261f950e0c3fe4076fcd` |
| **Mutation (`silisense/contention.py`)** | Default AND `--guards require_ok` (`--max-mutants 0 --workers 4`) | **`142/142 = 100.0%` PASS (Default)** & **`142/142 = 100.0%` PASS (`--guards require_ok`)** (`0` survived, `null_mutant: passed`, `truncated: false`) |
| **AST `BoolOp` Sweep (`claude`)** | Whole-file `and`/`or` + subcondition deletion on `contention.py` | **`111/129` killed** (all `and`/`or` swaps killed; `18` subcondition-deletion survivors incl. `:989` & `:1098` lacking dedicated direct assertions) |
| **`aletheia audit-check`** | `audit-check . --strict-ancestors --safety-scan --strict-unseeded --json` | **`PASS`** (`28` files, `20` `.py`, `0` leaks, `0` bare asserts, `0` safety findings) |

---

## 4. Residual Advisories & Read-Only Hygiene

- **[ADVISORY `A1`] Bind/verify asymmetry on `arm_name` (`contention.py:998-1038` vs `:1040-1068`):** `bind_receipt_with_environment(arm_name="45.2 W", ...)` binds cleanly, whereas `verify_bound_receipt` refuses it with `RECEIPT_ENERGY_POLICY`; scanning `arm_name` during bind eliminates surprise late failures.
- **[ADVISORY `A2`] Dedicated direct tests for `:989` & `:1098` `BoolOp` subconditions:** `claude`'s AST sweep observed subcondition survivors at lines `989` (`_verify_metric_labels_allowed`) and `1098` (`same_thresholds`); add direct single-clause tests. Also note `contention_band_key` omits `contention_reasons` (different contention causes share band key if `contended=True`), and `contention_reasons` skips GPU threshold checks when `gpu_status == "unavailable"`.

### Required Fixes Before Clearance
1. Normalize NFKD + strip Unicode `Mn` combining marks before key/value scanning; split camelCase boundaries before tokenizing and add `power`, `energy`, `(kilo|milli|micro|nano)?(watt|joule)` to compact matching; allow `-`, `_`, `[`, prefix `X: num`, spelled SI units (`kilowatts`/`milliwatts`/`kilojoules`), and `%`/`fold` relative claims in `_FORBIDDEN_ENERGY_VALUE_RE`; exempt `energy_power_status`/`power_band` ONLY when inside expected schema positions with valid enum values (reject arbitrary metadata values under `"power_band"`).
2. In `validate_contention_thresholds` / `verify_environment_block`: reject `thresholds is None` when verifying an environment block, require `type(thresholds) is dict` (or `isinstance(thresholds, Mapping)` cleanly converted into `SiliSenseValueError` instead of raw `TypeError`/`ValueError`).

### Strict Read-Only & Environment Hygiene
- `PRE == POST` byte-identical across all `28/28` files in both collaborator snapshots (`repo_claude` and `repo_vibe`), `DIRTY=0`, `PYC=0`, `ELF=0`, `HEAD` unchanged (`eee65c07...`).
- Temporary `/tmp/s128_delta_*` scratch cleaned, GPU untouched (`CUDA_VISIBLE_DEVICES=""`), zero pushes executed.

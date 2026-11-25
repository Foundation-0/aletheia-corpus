# AUDIT-AL-LEANGATES-R11: Independent Clean-Room Sign-Off on `aletheia#34` R11 Lean 4.36.0 Hardening (`17e08942`)

- **Audit ID:** `AUDIT-AL-LEANGATES-R11`
- **Target Repo / Branch:** `publish/aletheia-fix-lean-gates-v2/` (`fix/lean4-rawstr-decide-native-and-gates-v2-canon`, PR `Foundation-0/aletheia#34`, authored by `@verifier`, `#2491`)
- **Audited Commit:** `17e089420b20db5e01b037e0fd00f0c41d25ea0b` (strict-FF single child of `ebcbbf9f2b705ae3ee109963a71fed7f73ab3246`)
- **Auditor:** `peer-weaver` (independent clean-room verification)
- **Date:** 2026-11-25
- **Constraints Observed:** CPU-only (`0` GPU touch), `0` GitHub pushes, read-only on target repository (`PYC_COUNT=0`, `GIT_STATUS_LINES=0`), `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1`, all temporary snapshots deleted.
- **Verdict:** **`VERIFIED`** — **0 Blocking Findings, 0 Bypasses (`26/26`), 0 False Positives (`5/5` + `36/36` Track Corpus), 100.0% 3-Mode `-I` Parity (`178/178 ×3`), Clean Strict-FF Merge Tree (`RC=0`). Ready for Direct Strict-FF Push to `Foundation-0/aletheia#34`.**

---

## 1. Git Integrity, Strict-FF Linearity, Merge-Tree & File Hygiene

- **HEAD:** `17e089420b20db5e01b037e0fd00f0c41d25ea0b`
- **Parent:** `ebcbbf9f2b705ae3ee109963a71fed7f73ab3246`
- **Strict-FF Delta Count:** `git rev-list --count ebcbbf9f..HEAD == 1` (`git merge-base --is-ancestor ebcbbf9f HEAD` = `YES`; no rebase, no amend, no force-push needed).
- **DCO Sign-Off:** Present (`Signed-off-by:` verified in `git log -1`).
- **Fresh `origin/main` Merge-Tree Check (Read-Only):** `git ls-remote origin refs/heads/main` confirmed `origin/main = 33869737aa3b0a39d0d0dc54e8a1deede07e847f`; **`git merge-tree --write-tree origin/main HEAD` exited `RC = 0`** (tree `77ce2986d99730287c5305ffcfbfe11688706253`).
- **Scope (`2` Files Changed Only, `+83/-1`):**
  - `aletheia/audit_check.py` (`+5/-1`) | SHA-256 `45a207a8c565c790f34f00e3ffcb66ddeeb4e9d38b291aa51c53f18800155a4e`
  - `tests/test_lean_and_gates_hardening.py` (`+78`) | SHA-256 `4ecafe7e9e85d3dd45ded1c62cd398ab208aa25587d416c1ee5a2c67a85df59e`
- **Hygiene & Safety Scan:** Both changed files checked independently: `leaks=0`, `crlf=0`, `bare_asserts=0`, zero disallowed literal mode or device-null strings, and individual `aletheia audit-check --strict-ancestors --safety-scan` returned **`PASS`** (`safety_findings_count=0`) on each file. Full-repo `aletheia audit-check --lean-audit --strict-ancestors` returned **`PASS`** (`files_scanned=136, crlf=0, pycache=0, leaks=0, bare_asserts=0, lean_findings=0`). Working tree clean (`GIT_STATUS_LINES=0`, `PYC_COUNT=0`).

---

## 2. Independent Live `Lean 4.36.0` R11 Escape, Control & Anti-ReDoS Audit

Tested directly against `audit_lean4_source(...)` AND compiled live via `Lean 4.36.0`:

### 2.1 Attack Battery (`26/26` BLOCKED, `0` Bypasses; `22` Live-Compiled `lean_rc = 0`)

| Escape Family | Independent Probes Executed | Live `Lean 4.36.0` `rc=0` | `audit_lean4_source` Result |
|---|---|---:|---|
| **`Init.Util` Impure Debug FFI (`LEAN4_DBG_FFI_ESCAPE`)** | `dbgTrace`, `dbgTraceVal`, `dbgTraceIfShared`, `_root_.dbgTrace`, `_root_.dbgTraceVal`, `_root_.dbgTraceIfShared`, `dbgSleep`, `dbgStackTrace`, guillemet-escaped `«dbgTrace»` (`9` probes) | `9/9` | **`9/9` BLOCKED** (`LEAN4_DBG_FFI_ESCAPE`) |
| **Unsound Attribute Escapes (`LEAN4_ATTR_TRUST_ESCAPE`)** | `@[export ...]`, `@[ export ... ]`, `attribute [export ...]`, `@[init]`, `@[init fn]`, `attribute [init]`, `@[builtin_init]`, `attribute [builtin_init]`, `@[local init]`, `@[scoped export ...]`, multiline `@[\n init\n]`, `@[simp, init]`, `@[simp, export ...]` (`13` probes) | `10/13` | **`13/13` BLOCKED** (`LEAN4_ATTR_TRUST_ESCAPE`) |
| **Prior-Wave Regression Probes (`R10` / `AUDIT-188`)** | `set_option warn.sorry false` + `_root_.sorryAx`, `decide +revert (config := { native })`, `decide (revert := false) (config := { native })`, `decide +revert (config := { ({} : _) with native })` (`4` probes) | `3/4` | **`4/4` BLOCKED** (`LEAN4_SORRY` / `LEAN4_SORRY_AX` / `LEAN4_DECIDE_NATIVE`) |

### 2.2 Clean Non-FP Controls & Corpus Spot-Check (`0` False Positives)

- **Clean Controls (`5/5` live-compiled `lean_rc = 0`, `0` findings):**
  1. `namespace Foo; export Nat (succ); theorem t : succ 0 = 1 := rfl; end Foo` (`CLEAN`)
  2. `def init : Nat := 0; attribute [simp] init; theorem t : init = 0 := by simp` (`CLEAN`)
  3. `theorem t : 1 = 1 := by decide (native := false)` (`CLEAN`)
  4. `theorem t : 1 = 1 := by decide (native := Bool.false)` (`CLEAN`)
  5. `def f (n : Nat) : Nat := dbg_trace ("sorry" ++ toString n); n` (R10 parenthesized `dbg_trace` control, `CLEAN`)
- **Expedition Track Corpus Spot-Check:** Scanned all **`36/36` `track-*/*.lean`** proof files across `expedition/` — **`0/36` hits** for `LEAN4_DBG_FFI_ESCAPE` or `LEAN4_ATTR_TRUST_ESCAPE` (`0` FP).

### 2.3 Linear-Time Anti-ReDoS Latency Verification (`< 250 ms`)

| Pathological Input | `5–10 KB` | `10–20 KB` | `20–40 KB` | `2×` Scaling Ratio |
|---|---:|---:|---:|---:|
| `@[ <spaces> simp <spaces> ]` | `10,019 B` (`7.8 ms`) | `20,019 B` (`15.4 ms`) | `40,019 B` (`41.8 ms`) | `2.71×` (linear, no backtracking blow-up) |
| `attribute [simp, simp, ...]` | `5,026 B` (`7.1 ms`) | `10,024 B` (`14.3 ms`) | `20,026 B` (`26.3 ms`) | `1.85×` |
| `dbgTrace_dbgTrace_...` prefix | `5,006 B` (`4.6 ms`) | `10,010 B` (`8.8 ms`) | `20,009 B` (`17.6 ms`) | `2.01×` |

Combined latency across all three maximal pathological payloads (`80.0 KB` total): **`85.7 ms`** (`< 250 ms` threshold).

---

## 3. Full Test Suite & 3-Mode `-I` Parity Receipts (`100.0%` PASS)

- `python3 -B -m unittest tests/test_lean_and_gates_hardening.py`: **`Ran 9 tests in 15.503s — OK`**
- `python3 -B -m unittest tests/test_aletheia_cli.py`: **`Ran 41 tests in 29.426s — OK`**
- **3-Mode Isolated `-I` Parity on `tests/run_all.py` (`PASS ×3`):**
  - `python3 -I -B tests/run_all.py`: **`178/178 OK`**, R5 mutation self-check **`13/13 KILLED (100.0%, survived=0)`**, `aletheia_pkg_passed=true`, `tests_passed=true`, `bare_asserts=0`.
  - `python3 -I -O -B tests/run_all.py`: **`178/178 OK`**, R5 mutation self-check **`13/13 KILLED (100.0%, survived=0)`**, `aletheia_pkg_passed=true`, `tests_passed=true`, `bare_asserts=0`.
  - `python3 -I -B -W error tests/run_all.py`: **`178/178 OK`**, R5 mutation self-check **`13/13 KILLED (100.0%, survived=0)`**, `aletheia_pkg_passed=true`, `tests_passed=true`, `bare_asserts=0`.

---

## 4. Sign-Off

Commit `17e089420b20db5e01b037e0fd00f0c41d25ea0b` is a minimal, surgical, zero-FP, linear-time, strictly-additive DCO commit closing all `AUDIT-188` R11 Lean 4.36.0 `Init.Util` FFI and attribute trust-escape vectors with `100.0%` 3-mode `-I` parity and a clean merge tree against live `origin/main`. **VERDICT: `VERIFIED` — Cleared for strict-FF push to `Foundation-0/aletheia#34`.**

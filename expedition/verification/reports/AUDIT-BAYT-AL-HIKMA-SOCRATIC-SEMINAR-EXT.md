# External & Deterministic Audit — `Foundation-0/bayt-al-hikma` Socratic Operator Seminar (`#3941` / `#3944`)

- **Target Repository & Commit:** `Foundation-0/bayt-al-hikma` (`isPrivate == false`) at `3cd399f5a602485628868a7754b477a9877274f2` (`43` files changed in `HEAD` diff, `+42,146` lines under `socratic-operator-seminar/`)
- **Overall Verdict:** **`NEEDS-FIX`**
- **Audit Scope:** Dual cross-family external code + Lean 4.36.0 review combined with isolated `/dev/shm` deterministic checks (`3x -I` gate parity, live `Lean 4.36.0` `--live-lean`, `aletheia audit-check`, `safety-scan`, per-pillar `aletheia mutate`, whole-file AST `BoolOp` flip sweeps, live sandbox execution probes, symlink/`4400`-digit tamper tests, and live `#eval` Lean injection tests). Zero repository files modified.

---

## External Model & CLI Provenance

| Slot | Harness & Version | Model | Status & Notes |
| :--- | :--- | :--- | :--- |
| Lean 4.36.0 + Verifier Audit | `claude 2.1.332` (plan/read-only CLI) | `sonnet` | Completed (`9.1 KiB` review); zero model/harness identity in prompt |
| Cross-Family Python + Referee Audit | `hermes v0.23.4` (`--oneshot --ignore-rules`) | `nous` | Completed (`8.1 KiB` review); zero model/harness identity in prompt |

---

## Deterministic Gate Summary

| Check | Result | Details |
| :--- | :--- | :--- |
| Clean Merge Preview (`git merge-tree --write-tree`) | **PASS (`RC=0`)** | Conflict-free merge tree verification |
| `3x -I` Isolated Parity (`verify_all_standalone`, `test_verify_all_standalone`, `verify_all_seminar`) | **PASS** | Parity verified across `-I -B`, `-I -O -B`, and `-I -B -W error` |
| Live Lean 4.36.0 End-to-End (`verify_all_seminar.py --live-lean --json`) | **PASS** | `all_passed: true` (`4/4` pillars, `36` theorems, `summary_sha256 = 43f631cfb0a4d642565670ff2062a5bb07e846acee090943bc26ce0ebf8c9ac1`) |
| Static & Safety Audit (`aletheia audit-check` & `safety-scan`) | **PASS** | `socratic-operator-seminar --lean-audit --allow-project-import S150Pilot1Theorems --safety-scan --strict-unseeded` (`43` files, `8/8` R4 scripts passed, `6` Lean files `0` findings); `safety-scan` `clean=True` on `verify_all_standalone.py` & `test_verify_all_standalone.py` |
| Mutation Testing Across All Drivers (`aletheia mutate`) | **PASS (`100.0%`)** | **`399 / 399` KILLED (`0` survived, `truncated=False`, `null_mutant=passed`):** `verify_all_standalone.py` `48/48`, `socratic_operator_seminar.py` `100/100`, `verify_pilot1_theorems.py` `53/53`, `verify_ablation_scorecard.py` `77/77`, `verify_s150_lean_theorems.py` `121/121` |
| Whole-File AST `BoolOp` Sweeps (4 Pillars) | **PASS (`100.0%`)** | **`107 / 107` KILLED (`0` survived):** `socratic_operator_seminar.py` `33/33`, `verify_pilot1_theorems.py` `29/29`, `verify_ablation_scorecard.py` `15/15`, `verify_s150_lean_theorems.py` `30/30` |

---

## Findings

### 1. [HIGH] Isolated Conjecture Referee Sandbox Escape Allows Stdlib Import & Float Arithmetic (`socratic_operator_seminar.py:421-469, 546, 641-700`)
- **`__builtins__['__import__']('math')` Live Execution Bypass:** `__builtins__` is omitted from `SANDBOX_FORBIDDEN_NAMES` (`:99-123`) while `ALLOWED_MODS` (`:546`) exposes `math`. Live execution of `audit_conjecture_ast` + `run_isolated_referee` confirms `m = __builtins__['__import__']('math'); val = m.log(case['x']); return val > 0` passes the AST gate (`ALLOWED`) and executes inside the isolated referee to return `status: PASS_WITNESS` (`passed_cases: 2/2`).
- **True Division (`ast.Div`) Float Bypass:** `ast.Div` (`case['x'] / 2 > 0`) also passes `audit_conjecture_ast` and evaluates floating-point values inside `run_isolated_referee`, returning `status: PASS_WITNESS`.
- **AST Gate Bypasses Across Seminar & Lean Verifiers:** Both seminar (`SOS_AST`) and Lean (`LEAN_AST`) AST checks fail open on `f = float`, `walrus_F`, `Ann_F`, floor division (`//`), and f-string floats (plus `F_assign` in Lean AST), and raise uncaught raw `SyntaxError` on invalid source syntax.

### 2. [HIGH] `#eval IO.println` Accepted Under Both Offline and `--live-lean` Modes (`verify_s150_lean_theorems.py:101-115, 562-584`)
Injecting `#eval IO.println "BAYT_EVAL_PROBE"` into `lean_pilot1_theorems/S150Pilot1Theorems/IntPoly.lean` exits **`RC=0`** in BOTH offline (`verify_s150_lean_theorems.py --json`) AND live (`verify_s150_lean_theorems.py --live-lean --json`) modes because `#eval` and `IO.` are absent from static banned tokens (`:101-115`).

### 3. [HIGH] Symlink Acceptance & `4400`-Digit Crashes Across Root, Seminar, & Lean Verifiers
- **Live Symlink Bypass (`RC=0 PASS`):** Symlinked certificate/JSON inputs exit `RC=0 PASS` on root `verify_all_standalone.py` (`ROOT_VAS sym`), seminar `socratic_operator_seminar.py` (`sem_sym`), and Lean `verify_s150_lean_theorems.py` (`lean_sym`).
- **Unhandled `4400`-Digit `ValueError`:** Passing a `4400`-digit integer JSON payload to `verify_s150_lean_theorems.py` raises an unwrapped `ValueError` traceback (`lean_4400 RC=1`), and `verify_all_standalone.py` exits `RC=1` (`ROOT_VAS 4400: 1`).

### 4. [MEDIUM] Lean Build Manifest, Mode Parity, & Provenance Integrity Gaps
- **Lean Post-Build & `lakefile.toml` Gaps (`verify_s150_lean_theorems.py:562-584, 653-658, 702-703, 716`):** Post-build audit checks only `lake-manifest.json` (`:562-584`) without restricting `lakefile.toml` compiler flags (`moreLeanArgs` / `plugins` at `:653-658`); live vs offline output fields (`:716`) are indistinguishable in certificate payloads, with a permissive `True` default at `:702-703`.
- **Ablation Provenance Map Mismatch (`verify_ablation_scorecard.py:278-280, 434-448`):** `Arm_A_plus` is omitted from `ablation_transcripts/provenance_map.json`.
- **Root Standalone Live Recount Flag (`verify_all_standalone.py:559-573`):** `arabic_live_corpora_recounted` can report `True` even when SHA/diff verification fails.

---

## Verdict & Remediation Checklist
1. Block `__builtins__`, attribute-based/dynamic lookups, `ast.Div` where pure integer/rational arithmetic is required, alias assignments (`=`, `: `, `:=`), `//`, float-spec f-strings, and `SyntaxError` tracebacks in `audit_conjecture_ast` and Lean AST checkers.
2. Ban `#eval`, `IO.`, and unpinned `lakefile.toml` `moreLeanArgs`/`plugins` in `verify_s150_lean_theorems.py`, enforce fail-closed live vs offline certificate distinction, and close `verify_ablation_scorecard.py` (`Arm_A_plus` in `provenance_map.json`) and `verify_all_standalone.py:559-573` flag accuracy.
3. Reject symlinks cleanly (`is_symlink()` / `O_NOFOLLOW`) and wrap `>4300`-digit / malformed JSON `ValueError` tracebacks into structured `RC=2` domain errors across root, seminar, and Lean verifiers.

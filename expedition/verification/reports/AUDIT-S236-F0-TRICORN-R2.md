# Audit Report: `AUDIT-S236-F0-TRICORN-R2` (`Track S236` Foundation-0 Tri-Cornerstone)

- **Target**: `track-s236-f0-tricorn` (18 track files, snapshot-audited)
- **Audit Provenance**:
  - Independent pre-checks:
    - `cd lean && lake build`: `PASS` (16 jobs, exit 0, 0 warnings; `.lake/build` cleaned afterward).
    - `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit --strict-ancestors`: `PASS` (18 files scanned, 7 Lean files checked, 0 leaks, 0 Lean findings).
    - `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`): `verify_s236_f0_tricorn.py --check` (`CHECK_PASS theorems=79 axioms=Quot.sound,propext`, 3/3 exit 0) and `test_s236_f0_tricorn.py` (45/45 tests `OK`, 3/3 exit 0).
  - Auditor A: `vibe` (`mistral-large-4-0`, read-only `read_file`, 18/18 files).
  - Auditor B: `qwen` (`qwen4-max`, read-only `read_file`/`grep_search`/`glob`, 18/18 files).
  - Coordinator verification: Every R1 closure and R2 finding independently verified against source and `python3 -B` execution.
- **Severity Counts**: **0 CRITICAL / 1 HIGH / 1 MEDIUM / 1 LOW**
- **R1 Closure**: **16/16 CLOSED** (`0C / 0H / 0M / 0L` open from R1)
- **Verdict**: **`FAIL_FIX_REQUIRED`**

---

## R1 Closure Matrix (16/16 CLOSED)

| ID | Status | Location | Verification Evidence |
|---|---|---|---|
| **H1** | **CLOSED** | `aletheia_constructive_gate.py:365-402, 486-537, 617-648` | `_normalize_prop_expr` iteratively peels `let`/`letI`/`have`/`haveI`/`suffices`/`show`/`open`/`id`/`@id`/ascriptions; pinned by `test_r5_29`. |
| **H2** | **CLOSED** | `aletheia_constructive_gate.py:472, 856-870, 915-920` | `_has_prop_hypothesis` classifies all binders and peeled antecedents via `_is_propositional` (catches `h : P`, `h : Even n`); pinned by `test_r5_30`. |
| **H3** | **CLOSED** | `aletheia_constructive_gate.py:8-12, 84-261` | Self-contained Lean 4 lexer `_tokenize_lean_pos` (nested `/- -/`, raw/interp strings, char literals, guillemets, primes); zero `sys.path`/external imports; pinned by `test_r5_31`. |
| **M1** | **CLOSED** | `aletheia_constructive_gate.py:486-537` | `_peel_conclusion` uses a `while True` loop over `∀`/`forall`/`Π` and `→`; multi-`∀` bypass pinned by `test_r5_29`. |
| **M2** | **CLOSED** | `aletheia_constructive_gate.py:796-799` + `test_s236_f0_tricorn.py:262-264` | Arrow-split `sides[-1] in sides[:-1]` + `_is_propositional` flags `(A B) → (A B)`; `test_r5_26` now asserts `FAIL_TAUTOLOGICAL_HYPOTHESIS`. |
| **M3** | **CLOSED** | `aletheia_constructive_gate.py:651-774, 808, 988` | `_extract_declarations` parses `example`/`def`/`abbrev`/`instance`/`structure`/`inductive`/`variable`; `gate_m1_live` rejects `example`/unnamed `instance` and live-audits defs; pinned by `test_r5_32`. |
| **M4** | **CLOSED** | `aletheia_constructive_gate.py:1070-1149` + `lean/comparator.json` + `lean/S236/Challenge.lean` | `theorem_names` bidirectionally cross-checked against extracted declarations (`79/79`), challenge/solution modules resolved with traversal guard and import ban; pinned by `test_r5_33`. |
| **M5** | **CLOSED** | `lean/S236.lean:1-12` + `lean/lakefile.toml:3-7` + `verify_s236_f0_tricorn.py:200-217` | Root `S236.lean` added; `lake build` succeeds (`16` jobs, 0 warnings); pinned by `test_r5_34`. |
| **M6** | **CLOSED** | `verify_s236_f0_tricorn.py:59-65, 227-229` | Multi-needle split-string `HOST_NEEDLES` plus dynamic `$HOME` needle, scans itself; pinned by `test_r5_35`. |
| **L1** | **CLOSED** | `aletheia_constructive_gate.py:27-31` + `lean/S236/*.lean` | `set_option` in `FORBIDDEN_LEAN_TOKENS`; 0 occurrences in `lean/`; pinned by `test_r5_32`. |
| **L2** | **CLOSED** | `test_s236_f0_tricorn.py:67-75, 121, 141-142, 278-287` | Live-Lean controls hard-fail via `assertTrue(os.path.exists(...))`; no silent skips. |
| **L3** | **CLOSED** | `s236_exact_core.py:167-175` + `oracle_s236_independent.py:133-135` | Ad-hoc `7*p-25` proxy replaced by derived spectral bound `gap = 16*(k-1)-p-1` (`4*p <= gap*gap`) and independent difference-set SRG check. |
| **L4** | **CLOSED** | `oracle_s236_independent.py:41-58` + `test_s236_f0_tricorn.py:531` | Oracle `bulk_energy` uses raw cleared-denominator quadratic form `WᵀN2W/(D²·den2)` matching core `quad`; non-unit `W=[0,0,2]` parity pinned (`= "2"`). |
| **L5** | **CLOSED** | `oracle_s236_independent.py:26-29, 38-40, 64-88, 126, 148, 194` | Explicit `ValueError` domain guards added across all oracle entry points; pinned by `test_r5_36`. |
| **L6** | **CLOSED** | `lean/S236/CircCSS.lean:212-214` + `lean/S236/SchurOmitted.lean:112-116` | NonVacuity witnesses strengthened (`cssProd ... ≠ 0`, `ca 3 ≠ caAlt 3`, `gamma ≠ 0`). |
| **L7** | **CLOSED** | `verify_s236_f0_tricorn.py:219-280` | `scratch/` no longer pruned; counters (`pyc_count`, `crlf_count`, `host_leaks`) measured and fail-closed; pinned by `test_r5_35`. |

---

## New / Regression Findings (0C / 1H / 1M / 1L)

### HIGH (1)
1. **[R2-H1] `aletheia_constructive_gate.py:627` — Multiline `let`/`have` RHS `";"` insertion bypass in M2**
   - **Status**: **CONFIRMED** (reproduced: `theorem bad1 (P : Prop) (h : P) : let z :=\n  0; P := h` returns `{'gate': 'M2', 'status': 'PASS', 'theorems_checked': 1}`).
   - **Mechanism**: `_build_concl_tokens` inserts `";"` before the first next-line token whenever `in_local_rhs` is `True` (`ln > rhs_line and v not in (";", "in")`). When the `let`/`have` RHS value itself starts on the next line after `:=`, `";"` is inserted before `0`, yielding `let z := ; 0 ; P`, so `_normalize_prop_expr` stops at `0 ; P != P` and M2 misses the self-assumption.

### MEDIUM (1)
1. **[R2-M1] `aletheia_constructive_gate.py:742-745` — Section `variable` hypothesis missed under opaque tactics**
   - **Status**: **CONFIRMED** (reproduced: `variable (P : Prop) (h : P)\ntheorem bad2 : P := by assumption` returns `M2=PASS` and `_has_prop_hypothesis=False`).
   - **Mechanism**: `_extract_declarations` only inherits `active_vars` whose binder name appears literally in `sig_and_body_toks` or `included`. When a section `variable` hypothesis `h : P` is consumed by an opaque tactic (`by assumption`, `by exact ‹P›`, etc.), `h` is absent from `sig_and_body_toks`, bypassing both M2 self-assumption and M1 NonVacuity checks.

### LOW (1)
1. **[R2-L1] `verify_s236_f0_tricorn.py:239-240` — `.lake/` directories still pruned from hygiene walk**
   - **Status**: **CONFIRMED**.
   - **Mechanism**: `if d == ".lake": dirs.remove(d)` skips `.lake/` subdirectories during `verify_s236_f0_tricorn.py` hygiene scanning (residual of L7; mitigated when `aletheia audit-check` is run directly on the track).

---

## Rejected / False-Positive Findings (1)
- **`verify_s236_f0_tricorn.py:243, 266, 273` (flagged by Auditor A as LOW: "`STAGE1_VERDICT.json`/`STAGE1_REPORT.md` remain self-exempted from the hygiene scan/hash")**: **REJECTED**. Lines `252-263` read and scan both `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` for ELF magic bytes, CRLF, and host-path leaks; lines `253` and `272` only exclude them from `files_scanned` (`16`) and `hashes` (to avoid circular hashing of `STAGE1_VERDICT.json`), while line `242` only skips `.tmp.` staging prefixes.

---

## Required Remediation Summary
1. **[R2-H1]**: Fix `_build_concl_tokens` (`aletheia_constructive_gate.py:627`) so `";"` is only inserted after at least one RHS token has been consumed (not immediately after `:=` on a newline), and add a multiline `let`/`have` RHS regression test to `test_r5_29`.
2. **[R2-M1]**: Inherit all active section `variable` `Prop`-typed binders (or require explicit `include` / audit elaborated type signatures via Lean) in `_extract_declarations` (`aletheia_constructive_gate.py:742-745`), and add a `variable (h : P) ... := by assumption` regression test.

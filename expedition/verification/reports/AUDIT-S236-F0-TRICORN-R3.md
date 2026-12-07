# Audit Report: `AUDIT-S236-F0-TRICORN-R3` (`Track S236` Foundation-0 Tri-Cornerstone)

- **Target**: `track-s236-f0-tricorn` (18 track files, read-only snapshot-audited)
- **Audit Provenance**:
  - Independent pre-checks:
    - `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit --strict-ancestors`: `PASS` (18 files scanned, 7 Lean files checked, 0 leaks, 0 Lean findings, 0 safety findings).
    - `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`): `verify_s236_f0_tricorn.py --check` (`CHECK_PASS theorems=79 axioms=Quot.sound,propext`, 3/3 exit 0) and `test_s236_f0_tricorn.py` (45/45 tests `OK`, 3/3 exit 0).
  - Auditor A: `vibe` (`mistral-large-4-0`, read-only `read_file`, 18/18 files).
  - Auditor B: `qwen` (`qwen4-max`, read-only `read_file`/`grep_search`/`glob`, 18/18 files; initial 600s run timed out, focused rerun completed exit 0).
  - Coordinator verification: Every R2 closure and R3 finding (`R3-H1`, `R3-M1`, `R3-M3`) independently verified against source and `python3 -B` execution.
- **Severity Counts**: **0 CRITICAL / 1 HIGH / 3 MEDIUM / 6 LOW**
- **R2 Closure**: **3/3 CLOSED** (`R2-H1` closed as specified for top-level multiline `let`/`have`, with bracketed/nested follow-up `R3-H1`/`R3-M3`; `R2-M1` closed; `R2-L1` closed).
- **Verdict**: **`FAIL_FIX_REQUIRED`**

---

## R2 Closure Matrix (3/3 CLOSED)

| ID | Status | Location | Verification Evidence |
|---|---|---|---|
| **R2-H1** | **CLOSED** | `aletheia_constructive_gate.py:617-676` + `test_s236_f0_tricorn.py:329-353` | `_build_concl_tokens` tracks `rhs_has_tok` and `_LOCAL_RHS_CONT_OPS` so `;` is only inserted after at least one RHS token is consumed and not after trailing continuation operators; pinned by `test_r5_29` (multiline `let`/`have` cases). Bracketed/nested variants remain open under `R3-H1`/`R3-M3`. |
| **R2-M1** | **CLOSED** | `aletheia_constructive_gate.py:718-721, 766-774` + `test_s236_f0_tricorn.py:400-420` | `_extract_declarations` prepends all `active_vars` from section/namespace `variable` scopes to every declaration's `binders`, so opaque tactics (`by assumption`) cannot drop `Prop` hypotheses; pinned by `test_r5_32`. |
| **R2-L1** | **CLOSED** | `verify_s236_f0_tricorn.py:194, 220-278` + `test_s236_f0_tricorn.py:527-547` | `.lake/` pruning removed from `audit_hygiene` (`os.walk` inspects all subdirs; `.lake` exclusion confined to isolated build copy in `run_lake_build`); pinned by `test_r5_35` (`.lake/bad.pyc` -> `FAIL_BINARY_ARTIFACT`). |

---

## New / Regression Findings (0C / 1H / 3M / 6L)

### HIGH (1)
1. **[R3-H1] `aletheia_constructive_gate.py:639, 654` — M2 self-assumption bypass via bracketed multiline `let`/`have`**
   - **Status**: **CONFIRMED** (reproduced: `theorem bad (P : Prop) (h : P) : (let z := 0\n  P) := h` and `id (let z := 0\n  P)` both return `{'gate': 'M2', 'status': 'PASS', 'theorems_checked': 1}`).
   - **Mechanism**: `_build_concl_tokens` gates both `;` insertion (`and depth == 0` at line `639`) and `let`/`have` header detection (`elif depth == 0:` at line `654`). Any local binding inside parentheses/brackets (`(...)`, `id (...)`, `show ... from (...)`) is never registered and receives no `;`, so `_normalize_prop_expr` (`_strip_parens`) leaves `let z := 0 P` unpeeled and M2 misses the self-assumption.

### MEDIUM (3)
1. **[R3-M1] `verify_s236_f0_tricorn.py:240-241` — Hygiene temp-file exemption is prefix-based, not PID-exact**
   - **Status**: **CONFIRMED** (reproduced: `STAGE1_VERDICT.json.tmp.x.pyc` containing `\x00\x00` and a host-path needle returns `{'files_scanned': 0, 'pyc_count': 0, 'crlf_count': 0, 'host_leaks': 0, 'sha256': {}}`).
   - **Mechanism**: `fname.startswith("STAGE1_VERDICT.json.tmp.")` or `"STAGE1_REPORT.md.tmp."` skips all hygiene checks (ELF, `.pyc`, CRLF, host leaks, bare asserts) and SHA-256 hashing at any directory depth. Legitimate staging files use `.tmp.<pid>` (`verify_s236_f0_tricorn.py:113`), so the exemption should require an exact regex `^STAGE1_(?:VERDICT\.json|REPORT\.md)\.tmp\.\d+$` at root only.
2. **[R3-M2] `aletheia_constructive_gate.py:936-941` — NonVacuity companion check is existence-only, not instantiation**
   - **Status**: **CONFIRMED** (by inspection; no current defect in the 25 track companions, which all use concrete `decide`/witness terms).
   - **Mechanism**: M1 only checks `companion in report` and `_has_prop_hypothesis(companion) == False`, so a dummy `theorem nonvacuity_foo : True := trivial` would pass M1 without instantiating the parent theorem's hypotheses.
3. **[R3-M3] `aletheia_constructive_gate.py:644-646` — Single `in_local_rhs` flag fails on nested multiline `let`/`have`**
   - **Status**: **CONFIRMED** (reproduced: `theorem bad3 (P : Prop) (h : P) : let x := let y := 0\n  y\n  P := h` returns `{'gate': 'M2', 'status': 'PASS', 'theorems_checked': 1}`).
   - **Mechanism**: `_build_concl_tokens` clears `in_local_rhs` after emitting the inner `;` and has no stack to re-arm the outer `let x := ...` binding, leaving `let x := let y := 0 ; y P` unpeeled.

### LOW (6)
1. **[R3-L1] `aletheia_constructive_gate.py:686, 723-728, 766` — `include` parsed into unused set; `omit` not parsed** (fail-closed over-approximation; no `variable` in track).
2. **[R3-L2] `verify_s236_f0_tricorn.py:207` — `lake build` warning detection is substring-based** (`"warning:" in combined`; fail-closed only).
3. **[R3-L3] `aletheia_constructive_gate.py:1030-1044` — `audit_lean_spec_module` discards `info["theorems"]`** (benign: `S236.lean` and `Challenge.lean` contain only `def`s).
4. **[R3-L4] `aletheia_constructive_gate.py:1140-1160` + `lean/S236.lean` — `comparator.json` `solution_module = "S236"` import closure not enforced** (root `S236.lean` does not import submodules; benign here as `lake build` builds `S236.*`).
5. **[R3-L5] `TuranTrace.lean:139-142` / `GaugeShadow.lean:65-71` / `SchurOmitted.lean:52-56` — Lean formalization narrower than exact numeric core** (7 vs 11 Hasse primes; entrywise vs summed Frobenius; weaker PD2 hypothesis).
6. **[R3-L6] `s236_exact_core.py:151-153` vs `oracle_s236_independent.py:118-127` — `rayleigh_ok` conjunct not independently cross-checked by oracle** (both evaluate `True` on tested primes).

---

## Required Remediation Summary
1. **[R3-H1] & [R3-M3]**: Refactor `_build_concl_tokens` (`aletheia_constructive_gate.py:624-676`) to maintain a stack of local-binding states keyed by bracket depth so `let`/`have` headers and newline `;` insertion work at arbitrary bracket depth and nesting; add `(let z := 0\n  P)`, `id (let z := 0\n  P)`, and nested multiline `let` regression tests to `test_r5_29`.
2. **[R3-M1]**: Restrict the staging temp-file exemption in `audit_hygiene` (`verify_s236_f0_tricorn.py:240-241`) to root-level `STAGE1_(?:VERDICT\.json|REPORT\.md)\.tmp\.\d+$`, and add a `STAGE1_VERDICT.json.tmp.x.pyc` must-fail control to `test_r5_35`.

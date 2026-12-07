# Audit Report: `AUDIT-S236-F0-TRICORN-R5` (`Track S236` Foundation-0 Tri-Cornerstone)

- **Target**: `track-s236-f0-tricorn` (18 track files, read-only snapshot-audited)
- **Audit Provenance**:
  - Independent pre-checks:
    - `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit --strict-ancestors`: `PASS` (18 files scanned, 5 Python files, 3 JSON files, 7 Lean files checked, 0 leaks, 0 Lean findings, 0 safety findings, 0 ancestor permission findings).
    - `3x -I -B`: `verify_s236_f0_tricorn.py --check` (`CHECK_PASS theorems=83 axioms=Quot.sound,propext`, 3/3 exit 0) and `test_s236_f0_tricorn.py` (47/47 tests `OK`, 3/3 exit 0).
  - Auditor A: `vibe` (`mistral-large-4-0`, read-only `read_file`, 18/18 files, exit 0).
  - Auditor B: `qwen` (`qwen4-max`, read-only `read_file`/`grep_search`/`glob`, 18/18 files, exit 0).
  - Verification: All R4 closures and R5 findings (`R5-H1`, `R5-M1`) independently reproduced against the read-only snapshot with `python3 -B`.
- **Severity Counts**: **0 CRITICAL / 1 HIGH / 1 MEDIUM / 3 LOW**
- **Verdict**: **`FAIL_FIX_REQUIRED`**

---

## R4 Closure Matrix

| ID | Status | Location | Verification Evidence |
|---|---|---|---|
| **R4-H1** | **PARTIAL** -> **R5-M1** | `aletheia_constructive_gate.py:534-542, 934-976` | `_validate_nonvacuity_conjunct` and `_is_trivial_nonvacuity_concl` reject infix `∨`/`→`/`↔`, head `¬`/`Not`/`Or`/`Iff`, and trivial tautologies (`test_r5_39`), but prefix `And`/`Exists` forms are not decomposed (see `R5-M1`). |
| **R4-M1** | **CLOSED** | `aletheia_constructive_gate.py:670-676` | `variable` scans `vbinders` for `LOCAL_SIG_BINDERS` and raises `GateError("FAIL_VARIABLE_OR_INCLUDE_FORBIDDEN", "variable")` (`test_r5_32`, `test_r5_40`). |
| **R4-M2** | **CLOSED** | `aletheia_constructive_gate.py:677-678` | `include` raises `GateError("FAIL_VARIABLE_OR_INCLUDE_FORBIDDEN", "include")` (`test_r5_40`). |
| **R4-M3** | **CLOSED** (`def` path) | `aletheia_constructive_gate.py:756-770` | `prop_alias_types` excludes `Prop`-alias `def`s (`def P1 : Type := Prop`) from `data_types` (`test_r5_40`). Residual `structure`/`inductive : Prop` path tracked as `R5-H1`. |
| **R4-L1** | **CLOSED** | `aletheia_constructive_gate.py:1161-1165` | `audit_lean_spec_module` runs `_validate_axioms` via `elif rep:` even when `info["theorems"]` is empty. |
| **R4-L2** | **CLOSED** | `verify_s236_f0_tricorn.py:221-223` | `run_lake_build` strips ANSI SGR codes (`\x1b\[[0-9;]*[mK]`) and checks line-anchored/indented `warning:`/`error:` and `file:line:col:` patterns (`test_r5_34`). |
| **R4-L3** | **CLOSED** | `verify_s236_f0_tricorn.py:251, 263-266, 270` | `raw.decode("utf-8")` raises `VerifyError("FAIL_UTF8", rel_f)` on `UnicodeDecodeError`; `.py` check uses `low.endswith(".py")` (`test_r5_40`). |
| **R4-L4** | **CLOSED** | `aletheia_constructive_gate.py:680-684, 691-699` | `omit` stops at `_DECL_STOP_KEYWORDS` (incl. `end`) on the same line; `structure`/`inductive` binder and body tokens are scanned for `LOCAL_SIG_BINDERS` (`test_r5_40`). |

---

## R5 Findings (0C / 1H / 1M / 3L)

### HIGH (1)
1. **[R5-H1] `aletheia_constructive_gate.py:686-691` — Prop-valued `structure`/`inductive` misclassified as `data_types` (M1 & M2 bypass)**
   - **Reproduced**:
     ```lean
     structure Bad : Prop where
       h : False
     theorem vacuous (x : Bad) : 1 = 2 := False.elim x.h
     ```
     `_extract_declarations` adds `Bad` to `data_types` unconditionally at line 688 without checking its sort (`: Prop`). Consequently, `(x : Bad)` is treated as a data variable: `_check_entry_m2` returns `PASS` (ex-falso check only matches `("False",)`), and `check_axiom_profile` returns `{'gate': 'M1', 'status': 'PASS', 'profile': 'pure_constructive', 'theorems': 1, 'hypothesis_bundles_with_nonvacuity': 0, 'axiom_union': []}`.
   - **Note**: Latent in the current track (`TuranTrace.GI` is `Type`-sorted and there are no in-module `Prop`-sorted `structure`/`inductive` declarations).

### MEDIUM (1)
1. **[R5-M1] `aletheia_constructive_gate.py:534-542, 947-976` — Prefix `And` and `Exists` bypass positive-conjunct NonVacuity validation**
   - **Reproduced**:
     - `theorem foo (h : 0 < 1) : 0 <= 1 := Nat.zero_le 1` + `theorem nonvacuity_foo : And (0 < 1) (True ∨ False) := ⟨Nat.zero_lt_one, Or.inl trivial⟩` -> `M1 PASS`. `_split_conjuncts` only splits infix `∧`, so the second conjunct `(True ∨ False)` is never validated by `_validate_nonvacuity_conjunct`.
     - `theorem nonvacuity_foo : Exists (fun _ => ¬ (0 < 1)) := ⟨0, by decide⟩` -> `M1 PASS`. `_peel_exists` only peels `∃`, not prefix `Exists`.
   - **Note**: Latent in the current track (all 27 track `nonvacuity_*` companions use infix `∧` / `∃` and concrete `decide`/witness terms).

### LOW (3)
1. **[R5-L1] `aletheia_constructive_gate.py:978-1020`** — `_conj_instantiates_hyp` checks predicate/relation-group/arithmetic-op token overlap without checking argument equality (e.g., `MyPred 2` witnesses `h : MyPred 1`).
2. **[R5-L2] `aletheia_constructive_gate.py:1281-1293`** — `check_comparator_manifest` BFS traverses imports reachable from `solution_module` (`S236.lean`), which has no `import` lines; the 5 submodules built via `lakefile.toml` globs are not visited (benign here as none import `S236.Challenge`).
3. **[R5-L3] `aletheia_constructive_gate.py:966`** — `allow_forall_impl=True` permits `→` inside a `∀`-body when the parent hypothesis is `∀`-led (by design for conditional quantified hypotheses).

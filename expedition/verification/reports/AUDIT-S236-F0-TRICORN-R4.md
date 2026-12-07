# Audit Report: `AUDIT-S236-F0-TRICORN-R4` (`Track S236` Foundation-0 Tri-Cornerstone)

- **Target**: `track-s236-f0-tricorn` (18 track files, read-only snapshot-audited)
- **Audit Provenance**:
  - Independent pre-checks:
    - `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit --strict-ancestors`: `PASS` (18 files scanned, 7 Lean files checked, 0 leaks, 0 Lean findings, 0 safety findings).
    - `3x -I -B`: `verify_s236_f0_tricorn.py --check` (`CHECK_PASS theorems=83 axioms=Quot.sound,propext`, 3/3 exit 0) and `test_s236_f0_tricorn.py` (45/45 tests `OK`, 3/3 exit 0).
  - Auditor A: `vibe` (`mistral-large-4-0`, read-only `read_file`, 14/14 core/Lean/verdict files, exit 0).
  - Auditor B: `qwen` (`qwen4-max`, read-only `read_file`, focused R3-closure slices on `aletheia_constructive_gate.py` & `verify_s236_f0_tricorn.py`, exit 0).
  - Verification: All R3 closures and R4 findings (`R4-H1`, `R4-M1..M3`) independently reproduced against the snapshot with `python3 -B`.
- **Severity Counts**: **0 CRITICAL / 1 HIGH / 3 MEDIUM / 4 LOW**
- **Verdict**: **`FAIL_FIX_REQUIRED`**

---

## R3 Closure Matrix

| ID | Status | Location | Verification Evidence |
|---|---|---|---|
| **R3-H1 / R3-M3** | **CLOSED** (sig/local) | `aletheia_constructive_gate.py:576-595, 673-676` | `_find_decl_body_sep` and local-binder scan fail closed (`FAIL_TYPE_SIG_LOCAL_BINDING`) on `let`/`letI`/`have`/`haveI`/`suffices`/`open` at any bracket depth. `(let z := 0\n P)`, `id (let z := 0\n P)`, and nested `let x := let y := 0\n y\n P` all rejected. Residual `variable` path tracked as `R4-M1`. |
| **R3-M1** | **CLOSED** | `verify_s236_f0_tricorn.py:250-275` | `.tmp.` prefix exemption removed from `audit_hygiene`; pinned by `test_r5_35` (`STAGE1_VERDICT.json.tmp.x.pyc` -> `FAIL_BINARY_ARTIFACT`). |
| **R3-M2** | **PARTIAL** -> **R4-H1** | `aletheia_constructive_gate.py:841-857, 896-899` | `_is_trivial_nonvacuity_concl` and token-overlap check added, but syntactic bypasses remain (see `R4-H1`). |
| **R3-L1** | **PARTIAL** -> **R4-M2** | `aletheia_constructive_gate.py:641-648, 689-695` | `omit` parsed and applied, but `include` remains a no-op (see `R4-M2`). |
| **R3-L2** | **CLOSED** | `verify_s236_f0_tricorn.py:221` | `run_lake_build` uses line-anchored warning/error regex (`test_r5_34`); minor ANSI/indent note in `R4-L2`. |
| **R3-L3** | **CLOSED** | `aletheia_constructive_gate.py:981-1010` | `audit_lean_spec_module` runs M2 on extracted theorems and M1 when theorems exist (residual note in `R4-L1`). |
| **R3-L4** | **CLOSED** | `aletheia_constructive_gate.py:1065-1142` | `check_comparator_manifest` performs BFS over solution-module imports (`test_r5_33`). |
| **R3-L5** | **CLOSED** | `lean/S236/*.lean`, `lean/comparator.json` | 5 modules (`24+18+16+14+11 = 83` theorems), `[Quot.sound,propext]`, consistent with `STAGE1_VERDICT.json`. |
| **R3-L6** | **CLOSED** | `oracle_s236_independent.py:139-145` | `rayleigh_ok` independently computed and cross-checked against `s236_exact_core.py:173-179`. |

---

## R4 Findings (0C / 1H / 3M / 4L)

### HIGH (1)
1. **[R4-H1] `aletheia_constructive_gate.py:841-857, 896-899` — M1 `FAIL_NONVACUITY_WITNESS` remains a syntactic token-overlap heuristic**
   - **Reproduced**:
     - `theorem foo (n : Nat) (h : n > 0) : 0 <= n := Nat.zero_le n` + `theorem nonvacuity_foo : 0 <= 1 := by decide` -> `M1 PASS` (shares `0`, `<=`, which are absent from `_NONVACUITY_GENERIC`).
     - `theorem foo (h : MyPred 1) (n : Nat) : n + 1 = 1 + n := ...` + `theorem nonvacuity_foo : (1 = 1) ∨ True := Or.inr trivial` -> `M1 PASS` (`_is_trivial_nonvacuity_concl` only splits `∧`, not `∨`/implications/quantifiers, and `=`, `1` are non-generic).
     - `theorem nonvacuity_foo : ¬ MyPred 1 := ...` -> `M1 PASS` (proves the hypothesis vacuous rather than satisfiable).
   - **Note**: All 25 current track companions use concrete `decide`/witness terms; defect is in the gate's general enforcement.

### MEDIUM (3)
1. **[R4-M1] `aletheia_constructive_gate.py:636-640, 697-700` — `variable` binders bypass `LOCAL_SIG_BINDERS` check**
   - **Reproduced**: `variable (P : Prop) (h : let z := 0; P)\ntheorem bad : P := h` returns `{'gate': 'M2', 'status': 'PASS', 'theorems_checked': 1}`. `variable` binders are added via `_consume_binders` without scanning `btype` for `LOCAL_SIG_BINDERS`.
2. **[R4-M2] `aletheia_constructive_gate.py:641-648, 689-695` — `include` is a no-op**
   - **Reproduced**: `variable (h : 0 = 1)\nomit h\ninclude h\ntheorem t : False := Nat.noConfusion h` leaves `binders: []` and passes M1 with `hypothesis_bundles_with_nonvacuity: 0`, hiding `h` from both M1 and M2.
3. **[R4-M3] `aletheia_constructive_gate.py:710-712` — `Prop`-alias `def P1 : Type := Prop` pollutes `data_types`**
   - **Reproduced**: `def P1 : Type := Prop\ntheorem t (h : P1) : h -> h := fun x => x` adds `P1` to `data_types` (checks declared return sort `Type`, not body `Prop`), returning `M1 PASS` with `hypothesis_bundles_with_nonvacuity: 0`.

### LOW (4)
1. **[R4-L1] `aletheia_constructive_gate.py:1006-1010`** — `audit_lean_spec_module` only runs `check_axiom_profile` `if info["theorems"]` (benign on `S236.Challenge`, which has only `def`s).
2. **[R4-L2] `verify_s236_f0_tricorn.py:221`** — `run_lake_build` warning regex misses ANSI-prefixed or indented `warning:` lines on `rc == 0` (Lean 4.36 emits uncolored `file:line:col: warning:` under `LC_ALL=C.UTF-8`).
3. **[R4-L3] `verify_s236_f0_tricorn.py:262, 266`** — `raw.decode("utf-8")` raises uncaught `UnicodeDecodeError` instead of `VerifyError`; `.py` extension check is case-sensitive while binary extensions are lowercased.
4. **[R4-L4] `aletheia_constructive_gate.py:643, 649-655`** — `omit` greedy same-line `IDENT` loop can swallow `end <Name>` on the same line; `structure`/`inductive` fields are not scanned for `LOCAL_SIG_BINDERS`.

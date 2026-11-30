# Audit Report: `AUDIT-S236-F0-TRICORN-R6` (`Track S236` Foundation-0 Tri-Cornerstone)

- **Target**: `track-s236-f0-tricorn` (18 track files, read-only snapshot-audited)
- **Snapshot SHA-256** (sorted 18-file manifest): `9954bbf74390ec16fa18da5b5d20ec665e5f1feec419242ad8fea80c34e9caaf`
- **Audit Provenance**:
  - Independent pre-checks (CPU-only):
    - `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit --strict-ancestors`: `PASS` (18 files scanned, 5 Python files, 3 JSON files, 7 Lean files checked, 0 leaks, 0 Lean findings, 0 safety findings, 0 ancestor permission findings, 0 pycache).
    - `3x -I -B`: `verify_s236_f0_tricorn.py --check` (`CHECK_PASS theorems=83 axioms=Quot.sound,propext`, 3/3 exit 0) and `test_s236_f0_tricorn.py` (49/49 tests `OK`, 3/3 exit 0).
  - Auditor A: `vibe` (`mistral-large-4-0`, read-only `read_file`, 18/18 files, exit 0) -> `0C / 0H / 0M / 3L`, `PASS`.
  - Auditor B: `qwen` (`qwen4-max`, read-only `read_file`/`grep_search`/`glob`, 18/18 files, exit 0) -> `0C / 0H / 0M / 1L`, `PASS`.
- **Severity Counts**: **0 CRITICAL / 0 HIGH / 0 MEDIUM / 4 LOW** (advisory/informational hardening notes only; 0 blocking defects)
- **Verdict**: **`PASS`**

---

## R5 Closure Matrix

| ID | Status | Location | Verification Evidence |
|---|---|---|---|
| **R5-H1** | **CLOSED** | `aletheia_constructive_gate.py:659-690, 758-761` | `_is_nonprop_type_decl` allowlists only unannotated or explicit `Type*` / `Sort <k >= 1>` declarations; `Prop`, `Sort 0`, `Sort u`, and `Prop` aliases return `False` and are excluded from `data_types`. Covered by `test_s236_f0_tricorn.py:698-736` (`test_r5_41`). |
| **R5-M1** | **CLOSED** | `aletheia_constructive_gate.py:558-570, 996-1066` | `_split_conjuncts` recursively splits infix `∧` and prefix `And`/`Prod`/`PProd`; `_peel_exists` peels `∃` and `Exists`; `_validate_nonvacuity_conjunct` rejects head `¬`/`Not`/`Or`/`Iff` and top-level `∨`/`Or`/`→`/`↔` (both top-level and under `∀`). Covered by `test_s236_f0_tricorn.py:738-806` (`test_r5_41`). |
| **R5-L1** | **CLOSED** | `aletheia_constructive_gate.py:1068-1110` | `_conj_instantiates_hyp` retains ground numeric/constant tokens in `req_preds` so `MyPred 2` cannot witness `MyPred 1`. Covered by `test_s236_f0_tricorn.py:809-820` (`test_r5_42`). |
| **R5-L2** | **CLOSED** | `aletheia_constructive_gate.py:1376-1403` | `check_comparator_manifest` walks `sol_root` via `os.walk(..., followlinks=False)` to enqueue all `.lean` submodules (excluding `challenge_module`) even when `solution_module` has no `import` lines. Covered by `test_s236_f0_tricorn.py:821-846` (`test_r5_42`). |
| **R5-L3** | **CLOSED** | `aletheia_constructive_gate.py:1056, 1140-1157` | `allow_forall_impl` is scoped to parent theorems with a `∀`-led Prop hypothesis (`standalone_allow_impl` / `companion`). Covered by `test_s236_f0_tricorn.py:847-861` (`test_r5_42`). |

---

## Remaining Findings (0C / 0H / 0M / 4L — Advisory / Latent Only)

1. **[R6-L1] `aletheia_constructive_gate.py:566-570, 1045-1066`** — Prefix `And`/`Prod`/`PProd` with arity != 2 falls through `_split_conjuncts` without rejection by `_validate_nonvacuity_conjunct` (static-only path; ill-typed in Lean and blocked by live elaboration).
2. **[R6-L2] `aletheia_constructive_gate.py:659-662`** — `_is_nonprop_type_decl` returns `True` for unannotated `structure`/`inductive` (`body_toks[0] != ":"`); latent advisory note (unexercised: `TuranTrace.GI` is `Int`-valued `Type`).
3. **[R6-L3] `aletheia_constructive_gate.py:1395-1402`** — M3 import BFS only follows imports whose root matches `solution_module` root (mitigated by M1 live `#print axioms` across transitive dependencies).
4. **[R6-L4] `aletheia_constructive_gate.py:1418`** — M3 returns `nanoda_executed: False` while policy-enforcing `enable_nanoda=True` in `comparator.json` (informational Stage-1 status).

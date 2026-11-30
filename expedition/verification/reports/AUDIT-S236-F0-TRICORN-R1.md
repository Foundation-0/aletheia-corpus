# Audit Report: `AUDIT-S236-F0-TRICORN-R1` (`Track S236` Foundation-0 Tri-Cornerstone)

- **Target**: `track-s236-f0-tricorn` (15 track files, snapshot-audited)
- **Audit Provenance**:
  - Independent pre-checks: `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit --strict-ancestors` (`PASS`, 15 files, 0 leaks, 0 Lean findings); `verify_s236_f0_tricorn.py --check` (`CHECK_PASS theorems=79 axioms=Quot.sound,propext`, exit 0, `3x -I` parity `-I -B`, `-I -O -B`, `-I -B -W error` all `OK`).
  - Auditor A: `vibe` (`mistral-large-4-0`, read-only `read_file`, 15/15 files read).
  - Auditor B: `qwen` (`qwen4-max`, read-only `read_file`/`grep_search`/`glob`, 15/15 track files read).
  - Coordinator verification: Every finding independently reproduced or verified against source/execution (`lake build` and `python3 -B` gate probes).
- **Severity Counts**: **0 CRITICAL / 3 HIGH / 6 MEDIUM / 7 LOW**
- **Verdict**: **`FAIL_FIX_REQUIRED`**

---

## Executive Summary

The underlying Lean `4.36.0` mathematical formalization (`79` theorems across `5` files, axioms strictly `Quot.sound, propext`, zero `sorry`/`axiom`/`Classical.choice`/`native_decide`/`unsafe`) and the Exact-$\mathbb{Q}$ core vs. independent oracle parity are **sound and verified**. However, the **`aletheia_constructive_gate.py` enforcement layer and `lean/` Lake/manifest wiring** contain **3 HIGH** and **6 MEDIUM** defects that allow syntactic gate bypasses and break `lake build`, requiring remediation before the gate can be trusted as a standalone enforcement boundary.

---

## Findings

### CRITICAL (0)
- `NONE`

### HIGH (3)

1. **[H1] `aletheia_constructive_gate.py:145-161, 176-181` — M2 `let`/`have`/defeq wrapper bypass**
   - **Status**: **CONFIRMED** (reproduced: `theorem bad (h : P) : let z := 0; P := h` returns `M2=PASS, M1=PASS`).
   - **Mechanism**: `extract_theorems` captures everything between `:` and `:=` as `conclusion`, and `_peel_conclusion` only strips outer parentheses, a single `∀`, and top-level `→`. Wrapping the conclusion in `let z := 0; P` or `id P` causes `final != hyp`, defeating the self-assumption check.

2. **[H2] `aletheia_constructive_gate.py:239-275` — M1 NonVacuity checker blind to non-marker `Prop` hypotheses**
   - **Status**: **CONFIRMED** (reproduced: `theorem t (P : Prop) (h : P) : P ∧ P := ⟨h, h⟩` returns `M1=PASS, nonvac=0`).
   - **Mechanism**: `_has_prop_hypothesis` only checks `PROP_MARKERS.intersection(t)`. Bare `Prop` variables (`h : P`) or predicate applications (`h : Even n`) contain no marker token in `PROP_MARKERS`, so no `nonvacuity_*` companion theorem is required.

3. **[H3] `aletheia_constructive_gate.py:37-63` — Out-of-snapshot `sys.path`-injected external tokenizer dependency**
   - **Status**: **CONFIRMED**.
   - **Mechanism**: `_aletheia_root()` resolves `ALETHEIA_SRC_ROOT` or a relative `$HOME/Projects/...` path outside the track directory, prepends it to `sys.path`, and imports `aletheia.lean_r13b._tokenize_lakefile_lean`. The comment/string-aware lexer that M1/M2 depend on is not auditable within the snapshot, and a missing module raises raw `ModuleNotFoundError`/`ImportError` instead of a fail-closed `GateError`.

### MEDIUM (6)

1. **[M1] `aletheia_constructive_gate.py:176-181` — Single-`∀` peel bypass in M2**
   - **Status**: **CONFIRMED** (reproduced: `theorem bad (h : P) : ∀ x : Nat, ∀ y : Nat, P := fun _ _ => h` returns `M2=PASS`).
   - **Mechanism**: `_peel_conclusion` uses `if body[:1] == ("∀",):` instead of a `while` loop, leaving nested `∀` binders intact in `final`.

2. **[M2] `aletheia_constructive_gate.py:184-190` + `test_s236_f0_tricorn.py:249-250` — Application-form tautology gap locked into test suite**
   - **Status**: **CONFIRMED**.
   - **Mechanism**: `_is_propositional` returns `False` when `len(side) != 1` and no `PROP_MARKERS` are present. Consequently `h : (A B) → (A B)` is not flagged as tautological, and `test_r5_26` explicitly asserts `PASS` on this exact bypass.

3. **[M3] `aletheia_constructive_gate.py:22, 104-161` — M1/M2 audit only `theorem`/`lemma` declarations**
   - **Status**: **CONFIRMED**.
   - **Mechanism**: `THEOREM_KEYWORDS = frozenset({"theorem", "lemma"})`. A `sorry`-laden `example : False := by sorry`, `def`, or `instance` is never extracted by `extract_theorems` and emits no `#print axioms` line; section-level `variable` binders are also invisible to M2.

4. **[M4] `aletheia_constructive_gate.py:394-403` + `lean/comparator.json:2-15` — M3 manifest not semantically cross-validated**
   - **Status**: **CONFIRMED**.
   - **Mechanism**: `check_comparator_manifest` only verifies that `theorem_names` is a non-empty `list[str]` (10 names listed vs. 79 actual theorems) without checking existence against extracted Lean declarations, and ignores `challenge_module` (`"S236.Challenge"`, which does not exist in `lean/`).

5. **[M5] `lean/lakefile.toml:3-6` — Declared Lake default target `S236` is unbuildable**
   - **Status**: **CONFIRMED** (reproduced: `lake build` exits with code `1`, `error: no such file or directory: .../lean/S236.lean`).
   - **Mechanism**: `defaultTargets = ["S236"]` with `[[lean_lib]] name = "S236"` expects root module `lean/S236.lean`, which is absent. Because `run_lean` invokes standalone `lean <file>` per module, the PASS receipt does not attest `lake build` viability.

6. **[M6] `verify_s236_f0_tricorn.py:56, 208` — Single-needle host-path scan with split-string self-exemption**
   - **Status**: **CONFIRMED**.
   - **Mechanism**: `HOST_NEEDLE` only checks a single Unix prefix constructed via string concatenation (`"/" + "ho" + "me/"`), missing other host prefixes and exempting its own source, while `aletheia_constructive_gate.py:40` constructs paths dynamically via `os.environ["HOME"]`.

### LOW (7)

1. **[L1] `lean/S236/{GaugeShadow,SchurOmitted,TuranTrace,CircCSS,HalfTie}.lean:11,11,14,11,17` — `set_option linter.unusedSimpArgs false`**
   - **Status**: **CONFIRMED**. Benign linter-only suppression (no kernel/soundness impact), but violates a strict zero-`set_option` purity reading.
2. **[L2] `test_s236_f0_tricorn.py:271-277` — Live-Lean test controls silently skip when `lean` binary is absent**
   - **Status**: **CONFIRMED**. `if os.path.exists(lean_bin):` skips live M1 test controls if `.elan/bin/lean` is missing (`verify_s236_f0_tricorn.py --check` itself fails closed).
3. **[L3] `s236_exact_core.py:168-169` + `oracle_s236_independent.py:122-123` — Paley `ramanujan` flag uses shared ad-hoc proxy**
   - **Status**: **CONFIRMED**. Core (`d = 7*p - 25`) and oracle (`rhs = 16*k - 17 - p = 7*p - 25`) compute the same proxy rather than a Paley-graph eigenvalue bound.
4. **[L4] `oracle_s236_independent.py:50-56` — Oracle `bulk_energy` is a Rayleigh quotient vs. core's raw quadratic form**
   - **Status**: **CONFIRMED**. Oracle divides by `_vdot(W, W) * den2`; matches core only because `W` has unit norm in the fixed probe.
5. **[L5] `oracle_s236_independent.py:37, 63, 113, 179` — Asymmetric domain guards in independent oracle**
   - **Status**: **CONFIRMED**. Oracle omits core's explicit `ExactFail` domain checks (`c=0`, PD, modulus checks); fixed inputs are valid so parity holds.
6. **[L6] `lean/S236/CircCSS.lean:212-213` + `SchurOmitted.lean:128-130` — Weak NonVacuity witness content**
   - **Status**: **CONFIRMED**. `nonvacuity_sumTo_congr` instantiates `f = g` (reflexive), and `nonvacuity_theoremC_schur3_strict` omits `gamma ≠ 0`; gate checks companion existence only.
7. **[L7] `verify_s236_f0_tricorn.py:188-189, 220` — Hygiene scan prunes `.lake`/`scratch` and hardcodes zero counters**
   - **Status**: **CONFIRMED**. Counters are raise-guarded for scanned files, but `.lake`/`scratch` subdirectories are pruned unscanned.

### Rejected / Out-of-Scope Findings (1)
- **`AUDIT_PROMPT.txt:1` (flagged by Auditor B as LOW)**: `AUDIT_PROMPT.txt` is the temporary audit harness prompt placed inside the snapshot directory, not part of `track-s236-f0-tricorn/`.

---

## Required Remediation Summary

1. **H1 + M1**: Replace single-pass `_peel_conclusion` with a loop over `∀`, `let`, `have`, and `→` (or AST/elaboration-level check).
2. **H2 + M2**: Expand `_has_prop_hypothesis` and `_is_propositional` beyond `PROP_MARKERS` to cover `Prop`-typed binders, predicate applications, and compound arrow terms; update `test_r5_26` accordingly.
3. **H3**: Vendor or self-contain the Lean lexer inside the track (or wrap missing import in `GateError`), eliminating out-of-snapshot `sys.path` injection.
4. **M3 + M4 + M5**: Add `lean/S236.lean` (or fix `lakefile.toml` `roots`) so `lake build` passes, remove nonexistent `S236.Challenge` or align `comparator.json`, and cross-validate `theorem_names` against extracted Lean declarations.

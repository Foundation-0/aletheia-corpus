# Law 2b Formal Verification & Mechanical Bake-In Report (`CS-34`)

**Date:** 2026-12-04  
**Role:** Formal Verification & Aletheia Methodology Engineer (`law2b-transform-bakein`)  
**Scope:** CPU-only (`0` GPU, `K-06`), `0` edits to `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, or `AUDIT_LOG.md`, `AGENTS.md` untouched (`23,859 B < 24,000 B`).

---

## 1. Executive Summary

Aletheia **Law 2b (Transform-Before-Close / Anti-Premature-Abandonment & Anti-Oversimplification)** is now both **formally verified** in Pure-`Init` Lean `4.36.0` (`11/11` public theorems, **literal `[]` axioms**, `leanchecker --fresh RC=0`) and **mechanically baked in** across the Aletheia CLI/diagnostics engine (`aletheia-s168-velocity-engine`, `CS-34`) and the active `aletheia-research` Antigravity plugin (`SKILL.md` + `QUICK_REFERENCE.md`).

| Verification Pillar | Target | Verdict | Key Metric |
|---|---|---|---|
| Pure-`Init` Lean `4.36.0` | `$HOME/Projects/expedition/studies/aletheia_law2b_formal/Law2bTransformRescue.lean` | **PASS** | `11/11` public theorems, **literal `[]` axioms** (`0` `Classical.choice`/`propext`/`Quot.sound`), `leanchecker --fresh RC=0`, `0` Lean audit findings |
| Independent Verifier | `$HOME/Projects/expedition/studies/aletheia_law2b_formal/verify_law2b_formal.py` | **PASS** | `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical on `--live-lean` & `--self-test` (`10/10` R5 controls caught) |
| Engine `CS-34` Guard | `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/aletheia/law2b_rescue_guard.py` | **PASS** | `aletheia mutate --guards law2b_require --max-mutants 0`: **`25/25` mutants killed (`100.0%`, `0` survivors)**; `tests/run_all.py`: **`280/280` tests OK** under `-I -B -W error` |
| Diagnostics Health | `python3 -B -m aletheia diagnose $HOME/Projects/expedition [--check-law2b]` | **PASS** | Default `12` patterns: `health_score = 95.0`; `--check-law2b` (`13` patterns): **`health_score = 95.4`** (`CS-34: CLEAR`, `risk=0`); `--check-sop12 --check-law2b` (`14` patterns): **`health_score = 95.7`** |
| Plugin Rules & Validation | `$HOME/.gemini/config/plugins/aletheia-research/` | **PASS** | `agy plugin validate --strict`: **PASS** (`skills 1 · rules 1 · hooks 3`); `AGENTS.md = 23,859 B < 24,000 B` (untouched); `SKILL.md = 23,166 B < 24,000 B`; `4/4` SOP-12 + `62/62` hygiene tests OK |

---

## 2. Pure-`Init` Lean `4.36.0` Formalization (`studies/aletheia_law2b_formal/`)

### 2.1 Modeled Anti-Premature-Abandonment State Machine
File: `$HOME/Projects/expedition/studies/aletheia_law2b_formal/Law2bTransformRescue.lean`  
Toolchain: `leanprover/lean4:v4.36.0` (`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`)  
Dependencies: **Pure `Init` only** (`lake-manifest.json` `packages = []`, zero Mathlib, zero external imports, zero `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`/`grind`/`simp`/`dsimp`/`decide`/`set_option`).

Core inductive definitions:
- `SignalStrength`: `NoSignal`, `PromisingOrPartial`
- `FailureMode`: `CoordinateMismatch`, `OrderLag`, `ThresholdOrScaleShift`, `IsolatedAblationOversimplification`, `UnpreconditionedOrPrimalWall`, `HardStructuralWall`
- `TransformKind`: `CoordinateOrGaugeSplit`, `HigherOrderDerivative` (e.g. `vel -> accel -> jerk`), `ScaleOrKrylovThreshold`, `MultiPartCoupling` (anti-oversimplification), `DualOrPreconditioner`
- `ObstructionCert` (`certId`, `invarianceChecked`, `isHardImpossibility`, `ObstructionCert.isValid`)
- `ClosureScope` (`FullSystemImpossibility`, `SimplifiedModelScope`) & `SystemComplexity` (`subsystemCount`, `testedDof`, `isOversimplifiedSlice`, `scopeAllowedWithoutObstruction`)
- `PursuitState`: `ActivePursuit`, `InitialMiss`, `TransformRescueAttempted`, `ObstructionProved`, `RescuedPass`, `ClosedFalsifiedHonest`
- `Step` (unconstrained single-step transition relation including the banned `CS-34` `PrematureDismissal` shortcut so `Law2bCompliant` is genuinely load-bearing), `Law2bCompliant`, `Law2bTrace`, `UnconstrainedTrace`

### 2.2 Complete Theorem & Live `#print axioms` Inventory (11/11 Literal `[]`)

| # | Theorem | Formal Guarantee | Live `#print axioms` |
|---|---|---|---|
| 1 | `Law2bTransformRescue.no_direct_premature_close` | Direct 1-step `InitialMiss .PromisingOrPartial -> ClosedFalsifiedHonest` is impossible under `Law2bCompliant` | `[]` |
| 2 | `Law2bTransformRescue.no_premature_close` | **Theorem 1:** Arbitrary-length `Law2bTrace` from `InitialMiss .PromisingOrPartial` to `ClosedFalsifiedHonest` MUST pass through EITHER `TransformRescueAttempted` OR valid `ObstructionProved` (action + intermediate-state split) | `[]` |
| 3 | `Law2bTransformRescue.no_premature_close_from_active` | End-to-end corollary from `ActivePursuit` observing `.PromisingOrPartial` | `[]` |
| 4 | `Law2bTransformRescue.unconstrained_permits_premature_close` | **Non-tautology separation:** Omitting `Law2bCompliant` allows 1-step direct premature dismissal without rescue or obstruction | `[]` |
| 5 | `Law2bTransformRescue.transform_unlock_preserves_honesty` | **Theorem 2:** If `TransformRescueAttempted` still fails under matched controls, `ClosedFalsifiedHonest` IS cleanly reachable in 1 step (no sunk-cost loops; preserves Law 3/4 honesty) | `[]` |
| 6 | `Law2bTransformRescue.obstruction_enables_full_honest_close` | Valid `ObstructionCert` enables clean `ClosedFalsifiedHonest .FullSystemImpossibility` in 1 step from `ObstructionProved` | `[]` |
| 7 | `Law2bTransformRescue.oversimplification_action_requires_simplified_scope` | Step-level guard: closing a multi-part system (`subsystemCount >= 2`) from a `1`-DOF isolated ablation (`testedDof = 1`) without obstruction forces `SimplifiedModelScope` | `[]` |
| 8 | `Law2bTransformRescue.oversimplification_guard` | **Theorem 3:** Arbitrary-length trace guard: `ClosedFalsifiedHonest .FullSystemImpossibility` is unreachable when all non-obstruction closures test only a `1`-DOF isolated slice of a multi-part system | `[]` |
| 9 | `Law2bTransformRescue.multipart_coupling_lifts_scope_restriction` | Coupled multi-part evaluation (`testedDof >= 2`) cleanly lifts the 1-DOF scope restriction after failed `MultiPartCoupling` rescue | `[]` |
| 10 | `Law2bTransformRescue.all_five_transform_kinds_enable_rescue` | Every canonical `TransformKind` family admits a 2-step compliant rescue trace to `RescuedPass` | `[]` |
| 11 | `Law2bTransformRescue.law2b_non_vacuity_witness` | **Theorem 4:** Concrete reachable witnesses for `HigherOrderDerivative` rescue (`vel->accel->jerk`), `MultiPartCoupling` rescue, `ObstructionProved -> FullSystemImpossibility` close, post-rescue `SimplifiedModelScope` close, unconstrained premature close, and `NoSignal` close | `[]` |

### 2.3 Verification Commands & Results
- `lake build` -> `RC=0` (`Build completed successfully (4 jobs)`)
- `leanchecker --fresh Law2bTransformRescue` -> **`RC=0`**
- `python3 -I -B / -I -O -B / -I -B -W error verify_law2b_formal.py --live-lean` -> **`PASS` (3x bit-identical, 11/11 literal `[]` axioms)**
- `python3 -I -B / -I -O -B / -I -B -W error verify_law2b_formal.py --self-test` -> **`PASS` (3x bit-identical, 10/10 R5 adversarial controls caught)**
- `aletheia audit-check Law2bTransformRescue.lean --lean-audit --safety-scan` -> **`PASS` (`0` lean findings, `0` notices, `0` leaks, `0` safety findings)**
- `aletheia audit-check verify_law2b_formal.py --safety-scan --scripts verify_law2b_formal.py` -> **`PASS` (`1/1` R4 script passed, `0` bare asserts, `0` safety findings)**

---

## 3. Mechanical Engine & Plugin Guard (`CS-34: Law 2b Transform-Before-Close`)

### 3.1 Engine Integration (`aletheia-s168-velocity-engine`)
- **New module:** `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/aletheia/law2b_rescue_guard.py`
  - Stdlib-only, zero floats on trust paths, zero bare asserts, `O_NOFOLLOW | O_CLOEXEC` + `fstat` regular-file I/O, strict JSON (`loads_strict_json`), NFKC + hidden/zero-width Unicode (`Cf`, `U+034F`, `U+2800`, `U+FEFF`) + curly-quote/dash normalization, and clause-bounded negation-prefix checking (so *"without coordinate transform"* or *"no obstruction proved"* cannot evade `CS-34`).
  - **Scanners:** `detect_premature_closure(...)`, `diagnose_law2b_verdict_json(...)`, `diagnose_law2b_report(...)`, `diagnose_law2b_audit_log(...)`, `check_law2b_pattern(...)`, `run_self_test()`.
- **CLI & Diagnostics wiring (`aletheia/__init__.py`, `aletheia/diagnose.py`, `aletheia/cli.py`):**
  - Default `aletheia diagnose <dir>` preserves exact 12-pattern backward compatibility (`health_score = 95.0` on `$HOME/Projects/expedition`).
  - `aletheia diagnose <dir> --check-law2b` appends `CS-34` (`13` patterns, `health_score = 95.4`, `CS-34: CLEAR (risk=0)` on `$HOME/Projects/expedition`); combining `--check-sop12 --check-law2b` yields `14` patterns (`health_score = 95.7`).
  - New CLI subcommand: `python3 -B -m aletheia law2b-check [--self-test | --snippet-text ... | --report ... | --audit-log ... | --verdict-json ... | --expedition-dir ...] [--json]`.
- **R5 Adversarial Test Suite & `--guards` Mutation:** `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/tests/test_law2b_rescue_guard_r5.py`
  - **Positive controls caught (`ALERT`/`WARNING`):** `12` premature `FALSIFIED` abandonment variants (wins-1-regime, partial metric, near-miss, strong internal signal, beats baseline subset, fractional gate pass, regime-dependent gain, negated transform/obstruction evasion, zero-width `\u200b`/`\u200c`/`\u034f`, NFKC fullwidth, curly quotes) + `1`-DOF multi-part bio global impossibility overclaim (`ALERT`, `risk=80`) + unscoped `1`-DOF bio closure (`WARNING`, `risk=40`) + structured JSON verdict violations & `AUDIT_LOG.md` premature row detection.
  - **Negative controls clear (`CLEAR`, `risk=0`):** All 5 post-transform-rescue honest `FALSIFIED` closures, obstruction-backed honest `FALSIFIED`, pure `NoSignal`, `SimplifiedModelScope`-scoped 1-DOF bio closure, coupled multi-part closure, non-`FALSIFIED` verdicts, `FALSIFIED_OR_HELD_HONEST`, rule-doc framing, and fenced code examples.
  - **`--guards` R5 mutation verification:** `aletheia mutate aletheia/law2b_rescue_guard.py --work-root . --add-cwd --max-mutants 0 --guards law2b_require --test-cmd "python3 -I -B tests/test_law2b_rescue_guard_r5.py"` -> **`25/25` mutants killed (`100.0%`, `0` survivors, `PASS`)**.
  - **Full suite:** `python3 -I -B -W error tests/run_all.py` -> **`280/280` tests OK**, `13/13` fixture mutants killed, `aletheia` & `tests` R1-R4 self-audit **`PASS` (`0` bare asserts, `0` pycache)**.

### 3.2 Plugin Documentation Bake-In (`$HOME/.gemini/config/plugins/aletheia-research/`)
- `rules/AGENTS.md`: **untouched** -> **`23,859 B`** (`< 24,000 B` cap, `141 B` margin preserved).
- `skills/aletheia-research/SKILL.md`: added crisp 3-line Rule 20 (`Law 2b / CS-34 Transform-Before-Close`) & updated `CS-01..CS-34` -> **`23,166 B`** (`< 24,000 B` cap, `834 B` margin).
- `skills/aletheia-research/references/QUICK_REFERENCE.md`: added `CS-34` (`Law 2b`) entry (`19,145 B`).
- `agy plugin validate --strict $HOME/.gemini/config/plugins/aletheia-research` -> **`✔ Validation passed` (`skills 1 · agents 0 · rules 1 · hooks 3`)**.
- Plugin regression tests: `test_sop12_guard.py` (`4/4` OK) and `test_context_hygiene.py` (`62/62` OK).

---

## 4. Artifact SHA-256 Manifest

| Artifact | SHA-256 |
|---|---|
| `$HOME/Projects/expedition/studies/aletheia_law2b_formal/Law2bTransformRescue.lean` | `1f23e61b1ad05390d05744d4d1b2684ead0a973ecded4e70b8164467e8786d63` |
| `$HOME/Projects/expedition/studies/aletheia_law2b_formal/lakefile.toml` | `19b1a7d71dab3d276a656c5d011e3085fa72e29962774191cc1fe6563ba1ece2` |
| `$HOME/Projects/expedition/studies/aletheia_law2b_formal/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `$HOME/Projects/expedition/studies/aletheia_law2b_formal/verify_law2b_formal.py` | `152077ee42af792ee7d4b00887d5941f7707cbc91ecb1de8aa226841c4838d33` |
| `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/aletheia/law2b_rescue_guard.py` | `976dc3d0935c4d3ac9cb6c6fecd11fc868ede5924761bea94a8f4b75b8ae4ab8` |
| `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/tests/test_law2b_rescue_guard_r5.py` | `4d3d64befe07ae1989af0d802ae2a30c164a01cecf5607a1b1d9a2ef6b782657` |
| `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md` | `c2c80bbc733e98e6ff92b6c16ccbafcecb34ce2d1a970ccaef7784bc13c97375` |
| `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/references/QUICK_REFERENCE.md` | `26df12416e71d95755f2d5bc75978a091f517b8fb2dffd499e1661dd55b6e611` |
| `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` | `687fa21f2a554ecfb9c57ae547bdad9d867875e9cb11f7806ab64d989e128c42` |

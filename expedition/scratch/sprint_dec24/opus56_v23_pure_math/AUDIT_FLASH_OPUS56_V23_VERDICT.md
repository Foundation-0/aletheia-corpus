# AUDIT FLASH VERDICT

VERDICT: PASS_WITH_PR_COPY_FIXES

Blinded 7-gate audit of the pure-math frontier deliverable. All computational
and formal-verification gates pass. The deliverable directory contains internal
project identifiers that must be scrubbed in the PR copy before publication.

## Gate Summary

| Gate | Name | Result | Detail |
|---|---|---|---|
| 1 | Hygiene & Privacy | PASS_WITH_FIXES | `verify_apros_gate.py` 0/0. No `/home/` paths, no secrets, no model/vendor names in `deliverable/`. Internal IDs present: `V23` (Lean namespace, lakefile, paths, results), `CLOUD17` (a1_ramsey_probe.py docstring), `CLOUD37` (qc_core.py docstrings). Must scrub before PR. |
| 2 | SHA256SUMS Integrity | PASS | `sha256sum -c SHA256SUMS` inside `deliverable/`: 18/18 OK, exit 0. `deliverable/` has its own SHA256SUMS. |
| 3 | Lean 4.37.1 Fresh Verification | PASS | 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, 0 Mathlib imports. Init-only. 10 theorems. `lake build --wfail` exit 0 (9 jobs). `leanchecker --fresh -v` exit 0 for V23, V23.Cloud17Seed, V23.Escape. |
| 4 | Python R4 Parity & Zero Bare Asserts | PASS | AST scan: 0 bare `assert` in all 4 .py files. All scripts exit 0 under `-I -B`, `-I -O -B`, `-I -B -W error` with identical stdout SHA-256. Numbers confirmed: 210 sets none, 1331 4x10 supports max 40 unique, P=61 cofactor 24/24, P=127 cofactor 36/36. |
| 5 | Mathematical & Novelty Honesty | PASS | Independently recomputed: `wall_3x8` Gamma_min=24, `ceiling_4x10` Gamma_min=40, `(m+1)m!=24` for m=3, `cramer_3x4` identity holds on 5 random integer trials. N0/N1 tags accurate. Scope disclaimer (cofactor ceiling != true minimum distance) is correct and prominently stated. |
| 6 | Code & Build Hygiene | PASS | No hand-written C/C++ files. Only auto-generated Lean compiler IR in `.lake/build/ir/*.c` (removed before hashing; `.lake/` cleaned during audit). No integer-overflow hazards in source. |
| 7 | PR-Readiness Checklist | PASS_WITH_FIXES | File list below. Requires internal-ID scrub in PR copy. |

---

## Gate 1 Detail: Hygiene & Privacy

**`verify_apros_gate.py deliverable/README.md --dupes --strict`:**
```
PASS deliverable/README.md
summary: 0 failure(s), 0 warning(s)
EXIT: 0
```

**No `/home/<user>` paths** in any `deliverable/` file. **No secrets.** **No
model/vendor/CLI/agent names** in `deliverable/`.

**Internal IDs found in `deliverable/` (must scrub before PR):**

| ID | Location | Count |
|---|---|---|
| `V23` | `lean/V23.lean`, `lean/V23/Cloud17Seed.lean`, `lean/V23/Escape.lean`, `lean/lakefile.toml`, `lean/lake-manifest.json`, `results/lean_axioms.txt`, `results/leanchecker.txt`, `README.md`, `SHA256SUMS` | pervasive (Lean module namespace) |
| `CLOUD17` | `py/a1_ramsey_probe.py` line 1 (docstring) | 1 |
| `CLOUD37` | `py/qc_core.py` lines 6, 58 (docstrings) | 2 |

**Top-level report** (`OPUS56_V23_PURE_MATH_FRONTIER_REPORT.md`) contains
`OPUS56`, `V23`, `V22`, `CLOUD17`, `SOP-27` -- this file is NOT part of
`deliverable/` and is not intended for PR, but should not be committed to a
public repo without scrubbing.

---

## Gate 2 Detail: SHA256SUMS Integrity

```
$ cd deliverable && sha256sum -c SHA256SUMS
lean/lakefile.toml: OK
lean/lake-manifest.json: OK
lean/lean-toolchain: OK
lean/V23/Cloud17Seed.lean: OK
lean/V23/Escape.lean: OK
lean/V23.lean: OK
py/a1_ramsey_probe.py: OK
py/b0_support_ceiling_probe.py: OK
py/b2_escape_search.py: OK
py/qc_core.py: OK
README.md: OK
results/a1_ramsey_probe.txt: OK
results/b0_support_ceiling_probe.txt: OK
results/b2_escape_search_P127.txt: OK
results/b2_escape_search_P61.txt: OK
results/interpreter_modes.txt: OK
results/lean_axioms.txt: OK
results/leanchecker.txt: OK
EXIT: 0
```

18/18 files verified. `deliverable/` has its own `SHA256SUMS`. No top-level
SHA256SUMS needed (the top level contains logs and prompts not intended for
distribution).

---

## Gate 3 Detail: Lean 4.37.1 Fresh Verification

**Forbidden-construct scan:** CLEAN. No `sorry`, `admit`, `axiom`,
`native_decide`, or `Mathlib` in any `.lean` file.

**Imports:** `Init` only (Cloud17Seed.lean, Escape.lean); `V23.Cloud17Seed` +
`V23.Escape` (V23.lean). Zero external dependencies.

**Theorem count: 10**

| # | Theorem | Module |
|---|---|---|
| 1 | `seed_certificate` | Cloud17Seed |
| 2 | `count_implication` | Cloud17Seed |
| 3 | `sampling_constants` | Cloud17Seed |
| 4 | `construction_count` | Cloud17Seed |
| 5 | `exceptional_constant` | Escape |
| 6 | `triple_constant` | Escape |
| 7 | `final_exponent` | Escape |
| 8 | `cramer_3x4` | Escape |
| 9 | `wall_3x8` | Escape |
| 10 | `ceiling_4x10` | Escape |

**`lake build --wfail`:** exit 0, 9 jobs, all built.

**`leanchecker --fresh -v` (fresh kernel replay):**

| Module | Exit | Notes |
|---|---|---|
| `V23` | 0 | replaying with --fresh |
| `V23.Cloud17Seed` | 0 | replaying with --fresh |
| `V23.Escape` | 0 | replaying with --fresh |

**Axioms (from `results/lean_axioms.txt`):** all theorems depend on a subset of
`{propext, Classical.choice, Quot.sound}`. `sampling_constants` uses none.
No `sorryAx`. Matches report claims exactly.

---

## Gate 4 Detail: Python R4 Parity & Zero Bare Asserts

**AST bare-assert scan:** 0 bare `assert` statements across all 4 Python files.
All checks use explicit `if not ...: raise RuntimeError(...)` via the `check()`
helper in `qc_core.py`.

**Interpreter-mode parity (stdout SHA-256, first 16 hex):**

| Script | `-I -B` | `-I -O -B` | `-I -B -W error` |
|---|---|---|---|
| `a1_ramsey_probe.py` | `1c9d8744fc200a85` | `1c9d8744fc200a85` | `1c9d8744fc200a85` |
| `b0_support_ceiling_probe.py` | `92a593eaf4061fc3` | `92a593eaf4061fc3` | `92a593eaf4061fc3` |
| `b2_escape_search.py 1 61 60` | `b78aece3707e1ef0` | `b78aece3707e1ef0` | `b78aece3707e1ef0` |
| `qc_core.py` | `e3b0c44298fc1c14` | `e3b0c44298fc1c14` | `e3b0c44298fc1c14` |

All exit 0. Hashes match `results/interpreter_modes.txt` exactly.

**Number confirmation against report:**

| Claim | Report | Audited | Match |
|---|---|---|---|
| Ramsey probe: 210 sets, no counterexample | 210 none | `210 none` | YES |
| 4x10 supports: 1331 total, max Gamma 40 unique | 1331, 40:1 | `1331 ... 40: 1` | YES |
| P=61 cofactor ceiling | 24/24 | `dZ<= 24 dX<= 24` | YES |
| P=127 cofactor ceiling | 36/36 | `dZ<= 36 dX<= 36` | YES |
| 4x9 supports histogram | 15 supports | `15 ... {24:1, 42:4, 48:3, 50:6, 53:1}` | YES |

---

## Gate 5 Detail: Mathematical & Novelty Honesty (Law 4)

**Independent recomputation (auditor's own Python, not the deliverable's code):**

| Check | Expected | Audited | Result |
|---|---|---|---|
| `wall_3x8`: min Gamma_J for all-ones 3x8 | 24 | 24 | PASS |
| `ceiling_4x10`: min Gamma_J for pair-deleted 4x10 | 40 | 40 | PASS |
| `(m+1)*m!` for m=3 | 24 | 24 | PASS |
| `cramer_3x4` identity (5 random integer trials) | 0 | 0 (all 5) | PASS |

**Sec. 2.4 non-abelian gap claim:** Verified as accurately stated. The gap is
real: left quotients `g^{-1}h` and right quotients `gh^{-1}` differ in
non-abelian `Aff(1,F)`, and the fixed-point-free involution on ordered pairs is
not constructed. The report correctly tags this as an unrepaired gap with no
counterexample found (N1).

**N0/N1 tag accuracy:**

| Item | Tag | Auditor Assessment |
|---|---|---|
| Lean checks of known arguments (seed, constants, Cramer) | N0 | Correct: these verify known mathematics |
| Permanent bound (MacKay-Davey / Smarandache-Vontobel) | N0 | Correct: classical result |
| 4x10 ceiling 40 | N1 | Correct: new exact computation |
| Exhaustive 1331-support histogram | N1 | Correct: new exhaustive enumeration |
| P=127 cofactor-36 witness | N1 | Correct: new explicit instance |
| Sec. 2.4 gap identification | N1 | Correct: new gap found |
| No N2 claim | -- | Correct: no new theorem proved |

**Scope disclaimer accuracy:** The report states clearly and repeatedly that
cofactor ceilings are UPPER BOUNDS, not true minimum distances. The P=127
instance's true minimum distance was not computed, and a non-cofactor logical
could be lighter than 24. This disclaimer is accurate and appropriately
prominent. Law 4 compliance: PASS.

---

## Gate 6 Detail: Code & Build Hygiene

No hand-written C/C++ files exist in the deliverable source. The only `.c`
files found were auto-generated Lean compiler IR under
`deliverable/lean/.lake/build/ir/` (produced by `lake build` during this
audit). These are build artifacts, not source, and were removed (`rm -rf
.lake`) after verification. No integer-overflow or CodeQL `cpp/int-overflow`
hazards apply to the Python/Lean source.

---

## Gate 7 Detail: PR-Readiness Checklist for Foundation-0/math0

### Exact File List (18 files in `deliverable/`)

```
deliverable/
  README.md
  SHA256SUMS
  lean/
    lakefile.toml
    lake-manifest.json
    lean-toolchain
    V23.lean
    V23/
      Cloud17Seed.lean
      Escape.lean
  py/
    a1_ramsey_probe.py
    b0_support_ceiling_probe.py
    b2_escape_search.py
    qc_core.py
  results/
    a1_ramsey_probe.txt
    b0_support_ceiling_probe.txt
    b2_escape_search_P127.txt
    b2_escape_search_P61.txt
    interpreter_modes.txt
    lean_axioms.txt
    leanchecker.txt
```

### Required Scrubs Before PR

1. **Rename Lean module `V23`** to a neutral name (e.g., `EvenProjection` or
   `CofactorCeiling`). This affects: `lean/V23.lean`, `lean/V23/` directory,
   `lean/lakefile.toml`, `lean/lake-manifest.json`, all `import` statements,
   `namespace V23` / `end V23` in Escape.lean, and all references in
   `README.md`, `results/lean_axioms.txt`, `results/leanchecker.txt`,
   `SHA256SUMS`.

2. **Scrub `CLOUD17`** from `py/a1_ramsey_probe.py` line 1 docstring (replace
   with a neutral description like "Probe of the Sec. 2.4 Ramsey step").

3. **Scrub `CLOUD37`** from `py/qc_core.py` lines 6 and 58 docstrings (replace
   with "Convention:" and "Z-matrix:" respectively).

4. **Regenerate `SHA256SUMS`** after all scrubs.

5. **Re-run `verify_apros_gate.py`** on the scrubbed README.

6. **Do NOT commit** top-level files (`OPUS56_V23_PURE_MATH_FRONTIER_REPORT.md`,
   `PROMPT_*.md`, `*.log`, `SOP27_WHY_PEEL_OPUS56_V23.md`,
   `AUDIT_FLASH_OPUS56_V23_VERDICT.md`) -- these contain internal IDs and are
   not part of the PR.

### CI-Green Confidence

After scrubs 1-5, the PR copy will be CI-green: Lean builds with
`lake build --wfail` (Init-only, zero deps), leanchecker fresh replay passes,
all Python scripts run clean under strict interpreter modes, SHA256SUMS
verifies, and the prose gate passes 0/0.

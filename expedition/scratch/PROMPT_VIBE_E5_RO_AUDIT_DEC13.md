# Independent Read-Only Technical Audit of Four Study Bundles

You are an independent read-only technical auditor inspecting four self-contained study directories in the current working directory. You have only the `read_file` tool available (no shell or directory-listing tools). Use **parallel `read_file` calls** efficiently to inspect every code, proof, script, and documentation file thoroughly and complete the full audit within **20 turns**.

## Complete File Manifest (Relative to Working Directory)

1. **`pr1_weft275/`**
   - `pr1_weft275/STUDY.md` (71 lines)
   - `pr1_weft275/check.sh` (98 lines)
   - `pr1_weft275/lean/lean-toolchain` (1 line), `pr1_weft275/lean/lakefile.toml` (10 lines), `pr1_weft275/lean/lake-manifest.json` (6 lines)
   - `pr1_weft275/lean/MoeRouterPinningCert.lean` (704 lines)
   - `pr1_weft275/python/verify_moe_pinning.py` (462 lines)
   - `pr1_weft275/src/moe_pinning_cert.c` (904 lines)
   - `pr1_weft275/python/certificate.json` (1 line, 175 KB — inspect snippet only if needed to verify schema consistency)

2. **`pr2_ground0_47/`**
   - `pr2_ground0_47/STUDY.md` (132 lines)
   - `pr2_ground0_47/check.sh` (63 lines)
   - `pr2_ground0_47/lean/lean-toolchain` (1 line), `pr2_ground0_47/lean/lakefile.toml` (5 lines)
   - `pr2_ground0_47/lean/RewriteHolonomyCert.lean` (1040 lines)
   - `pr2_ground0_47/python/verify_rewrite_holonomy.py` (273 lines)
   - `pr2_ground0_47/src/rewrite_holonomy_cert.c` (249 lines)
   - `pr2_ground0_47/certificate.json` (1 line, 25 KB — inspect snippet only if needed)

3. **`pr3_weftloom53/`**
   - `pr3_weftloom53/STUDY.md` (65 lines)
   - `pr3_weftloom53/check.sh` (110 lines)
   - `pr3_weftloom53/lean/lean-toolchain` (1 line), `pr3_weftloom53/lean/lakefile.toml` (8 lines), `pr3_weftloom53/lean/lake-manifest.json` (6 lines)
   - `pr3_weftloom53/lean/OrthogonalForgettingCert.lean` (4043 lines)
   - `pr3_weftloom53/python/verify_orthogonal_forgetting.py` (1378 lines)
   - `pr3_weftloom53/src/orthogonal_forgetting_cert.c` (1938 lines)
   - `pr3_weftloom53/certificate.json` (710 lines, 21 KB — inspect header/tail if needed)

4. **`pr4_math0_101/`**
   - `pr4_math0_101/STUDY.md` (148 lines)
   - `pr4_math0_101/check.sh` (77 lines)
   - `pr4_math0_101/lean/lean-toolchain` (1 line), `pr4_math0_101/lean/lakefile.toml` (6 lines)
   - `pr4_math0_101/lean/GeneralQIncidenceMatroidCert.lean` (1796 lines)
   - `pr4_math0_101/python/verify_general_q_matroid.py` (258 lines)
   - `pr4_math0_101/src/general_q_matroid_cert.c` (285 lines)
   - `pr4_math0_101/certificate.json` (8 lines, 3 KB)

## Audit Checklist (Inspect EVERY Study Thoroughly)

Read all `STUDY.md`, `check.sh`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `.lean`, `.c`, and `.py` files across all four directories (use line offsets/limits in parallel `read_file` calls to cover long files completely). Check specifically for:

1. **Lean 4 Proof Integrity & Non-Triviality**:
   - Any `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `partial`, or external library / Mathlib imports.
   - Any **tautological identities** (`4 = 4`, `X = X`, hardcoded concrete evaluations masquerading as universal theorems, or trivially satisfied / vacuous hypotheses).
   - Whether proved theorem statements genuinely support the mathematical claims made in `STUDY.md`, including any discrepancy in quantifiers, dimensions, edge cases, or exact formulas.

2. **C11 & Python Implementation Soundness (`src/*.c`, `python/*.py`, `check.sh`)**:
   - Hardcoded pass flags, skipped validations, dummy returns, stubbed tests, or shortcuts.
   - Hoistable benchmark loops (loop-invariant work or dead sinks that an optimizing compiler can hoist out of timed loops).
   - Unguarded division by zero, signed integer overflow / UB, unchecked allocations or file I/O, or numerical edge-case shortcuts.
   - Bare Python `assert` statements used for verification logic (which are stripped under `python3 -O`), or mismatches between C11, Python, and Lean checks / certificate schemas.
   - Shell script (`check.sh`) bugs, missing error checks, or claims not actually exercised by `check.sh`.

3. **Documentation, Scope Honesty, and Hygiene (`STUDY.md`, `check.sh`, comments)**:
   - Overclaimed scope (claiming general/universal proofs when only concrete/finite cases are proved, or unsupported performance/accuracy claims).
   - Internal tracking IDs (e.g., internal project, track, wave, experiment, workflow, audit, or ticket codes).
   - Host-path leaks (e.g., absolute local filesystem paths containing user home directories or machine-specific paths).

## Required Output Format

At the end of your audit, output a clean structured report with:
1. A **Summary Table** listing all 4 directories (`pr1_weft275`, `pr2_ground0_47`, `pr3_weftloom53`, `pr4_math0_101`), each with an explicit verdict: `PASS`, `PASS_WITH_CAVEAT`, or `FAIL`.
2. **Per-Directory Detailed Findings** (`pr1_weft275`, `pr2_ground0_47`, `pr3_weftloom53`, `pr4_math0_101`), listing every concrete defect, caveat, or verified check with exact `relative/path:line` citations. If a study is `PASS`, state explicitly what was checked and confirmed clean.

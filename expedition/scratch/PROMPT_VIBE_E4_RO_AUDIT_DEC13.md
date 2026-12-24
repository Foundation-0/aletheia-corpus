# Independent Read-Only Technical Audit of Six Study Bundles

You are an independent read-only technical auditor inspecting six self-contained study directories in the current working directory. You have only the `read_file` tool available (no shell or directory-listing tools). Use **parallel `read_file` calls** efficiently to complete the full audit within **20 turns**.

## Complete File Manifest (Relative to Working Directory)

1. **`pr1_holosphere27/`**
   - `pr1_holosphere27/STUDY.md` (104 lines)
   - `pr1_holosphere27/check.sh` (55 lines)
   - `pr1_holosphere27/lean/lean-toolchain` (1 line), `pr1_holosphere27/lean/lakefile.toml` (5 lines), `pr1_holosphere27/lean/lake-manifest.json` (6 lines)
   - `pr1_holosphere27/lean/Cayley.lean` (1341 lines)
   - `pr1_holosphere27/python/verify_cayley_retraction.py` (285 lines)
   - `pr1_holosphere27/src/cayley_retraction_cert.c` (568 lines)
   - `pr1_holosphere27/certificate.sha256` (1 line), `pr1_holosphere27/certificate.json` (138 lines, 225 KB — inspect header/tail only if needed)

2. **`pr2_optifab36/`**
   - `pr2_optifab36/STUDY.md` (51 lines)
   - `pr2_optifab36/check.sh` (69 lines)
   - `pr2_optifab36/lean/lean-toolchain` (1 line), `pr2_optifab36/lean/lakefile.toml` (6 lines), `pr2_optifab36/lean/lake-manifest.json` (6 lines)
   - `pr2_optifab36/lean/CayleyAtlas.lean` (2091 lines)
   - `pr2_optifab36/python/verify_cayley_atlas.py` (681 lines)
   - `pr2_optifab36/src/cayley_atlas_cert.c` (1917 lines)
   - `pr2_optifab36/certificate.json` (2829 lines — inspect header/tail only if needed)

3. **`pr3_silic0n8/`**
   - `pr3_silic0n8/STUDY.md` (111 lines)
   - `pr3_silic0n8/check.sh` (98 lines)
   - `pr3_silic0n8/lean/lean-toolchain` (1 line), `pr3_silic0n8/lean/lakefile.toml` (5 lines), `pr3_silic0n8/lean/lake-manifest.json` (6 lines)
   - `pr3_silic0n8/lean/ConductiveElmoreCert.lean` (937 lines)
   - `pr3_silic0n8/python/verify_conductive_elmore.py` (213 lines)
   - `pr3_silic0n8/src/conductive_elmore_cert.c` (284 lines)
   - `pr3_silic0n8/certificate.json.sha256` (1 line), `pr3_silic0n8/certificate.json` (1 line, 5 KB)

4. **`pr4_math0_100/`**
   - `pr4_math0_100/STUDY.md` (95 lines)
   - `pr4_math0_100/check.sh` (114 lines)
   - `pr4_math0_100/lean/lean-toolchain` (1 line), `pr4_math0_100/lean/lakefile.toml` (6 lines), `pr4_math0_100/lean/lake-manifest.json` (6 lines)
   - `pr4_math0_100/lean/DisjointTranspositionBecCert.lean` (4590 lines)
   - `pr4_math0_100/python/verify_dt_2sat_bec.py` (1223 lines)
   - `pr4_math0_100/src/dt_2sat_bec_cert.c` (1699 lines)
   - `pr4_math0_100/dt_bec_input.txt` (780 lines), `pr4_math0_100/certificate.json` (1 line, 11 KB)

5. **`pr5_gravity37/`**
   - `pr5_gravity37/STUDY.md` (161 lines)
   - `pr5_gravity37/check.sh` (60 lines)
   - `pr5_gravity37/lean/lean-toolchain` (1 line), `pr5_gravity37/lean/lakefile.toml` (6 lines)
   - `pr5_gravity37/lean/SymplecticJeansCert.lean` (1097 lines)
   - `pr5_gravity37/python/verify_symplectic_jeans.py` (251 lines)
   - `pr5_gravity37/src/symplectic_jeans_cert.c` (293 lines)
   - `pr5_gravity37/certificate.json` (61 lines)

6. **`pr6_spectral_inertia7/`**
   - `pr6_spectral_inertia7/STUDY.md` (110 lines)
   - `pr6_spectral_inertia7/check.sh` (114 lines)
   - `pr6_spectral_inertia7/lean/lean-toolchain` (1 line), `pr6_spectral_inertia7/lean/lakefile.toml` (7 lines), `pr6_spectral_inertia7/lean/lake-manifest.json` (6 lines)
   - `pr6_spectral_inertia7/lean/CurlSchur/Basic.lean` (2837 lines)
   - `pr6_spectral_inertia7/python/verify_curl_schur.py` (1210 lines)
   - `pr6_spectral_inertia7/src/curl_schur_cert.c` (2433 lines)
   - `pr6_spectral_inertia7/certificate.json` (1 line, 34 KB)

## Audit Checklist (Inspect EVERY Study Thoroughly)

Read all `STUDY.md`, `check.sh`, `lakefile.toml`, `lake-manifest.json`, `.lean`, `.c`, and `.py` files across all six directories (use line offsets/limits in parallel `read_file` calls to cover long files completely). Check specifically for:

1. **Lean 4 Proof Integrity & Non-Triviality**:
   - Any `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `implemented_by`, or external library / Mathlib imports.
   - Any **tautological numeric identities** (`4 = 4`, `X = X`, hardcoded concrete numeric evaluations masquerading as universal theorems, or trivially satisfied / vacuous hypotheses).
   - Whether theorems actually match the mathematical claims stated in `STUDY.md`.

2. **C11 & Python Implementation Soundness (`src/*.c`, `python/*.py`, `check.sh`)**:
   - Hardcoded pass flags, skipped validations, dummy returns, or stubbed tests.
   - Hoistable benchmark loops (loop-invariant work or dead sinks that an optimizing compiler can hoist out of timed regions).
   - Unguarded division by zero, signed integer overflow / UB, unchecked allocations or file I/O, or numerical edge-case shortcuts.
   - Bare Python `assert` statements used for verification logic (which are stripped under `-O`), or mismatches between C11, Python, and Lean checks.

3. **Documentation, Scope Honesty, and Hygiene (`STUDY.md`, `check.sh`, comments)**:
   - Overclaimed scope (claiming general/universal proofs when only concrete/finite cases are proved, or unsupported performance/accuracy claims).
   - Internal tracking IDs (e.g., internal project, track, wave, experiment, workflow, or ticket codes).
   - Host-path leaks (e.g., absolute local filesystem paths containing user home directories).

## Required Output Format

At the end of your audit, output a clean structured report with:
1. A **Summary Table** listing all 6 directories (`pr1_holosphere27` through `pr6_spectral_inertia7`), each with an explicit verdict: `PASS`, `PASS_WITH_CAVEAT`, or `FAIL`.
2. **Per-Directory Detailed Findings** (`pr1_holosphere27` through `pr6_spectral_inertia7`), listing every concrete defect, caveat, or verified check with exact `relative/path:line` citations. If a study is `PASS`, state explicitly what was checked and confirmed clean.

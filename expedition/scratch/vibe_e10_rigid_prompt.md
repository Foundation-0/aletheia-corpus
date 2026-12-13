You are an independent read-only technical auditor performing a rigorous, end-to-end review of a mathematical software pull request located under `rigid_pr27/` in the current working directory.

You ONLY have the `read_file` tool (no shell/bash tool). Issue parallel `read_file` calls to inspect all 20 files thoroughly. For files longer than 1,000 lines, read them in contiguous slices so no code or proof line is skipped. For the 4 large numeric coordinate certificate JSON files (`d5_deg0_c1.json`, `d6_deg_minus1_c1.json`, `d6_deg_plus1_c1.json`, `d6_ico_plus11_c1.json`), inspect their full structure (headers, metadata, schema, exact rational fields, sample entries, and tails — or full contents if feasible within your turn budget) while reading 100% of every Lean, C11, Python, test, README, workflow, manifest, and summary JSON file end-to-end.

## Target File Manifest (20 files under `rigid_pr27/`)
1. `rigid_pr27/.github/workflows/harmonic-poincare-hopf-lp.yml` (102L)
2. `rigid_pr27/studies/harmonic-poincare-hopf-lp/README.md` (89L)
3. `rigid_pr27/studies/harmonic-poincare-hopf-lp/certificates/experiment_summary.json` (54L)
4. `rigid_pr27/studies/harmonic-poincare-hopf-lp/lean/.gitignore` (1L)
5. `rigid_pr27/studies/harmonic-poincare-hopf-lp/lean/lean-toolchain` (1L)
6. `rigid_pr27/studies/harmonic-poincare-hopf-lp/lean/lakefile.toml` (6L)
7. `rigid_pr27/studies/harmonic-poincare-hopf-lp/lean/lake-manifest.json` (6L)
8. `rigid_pr27/studies/harmonic-poincare-hopf-lp/lean/HarmonicPoincareHopf.lean` (12L)
9. `rigid_pr27/studies/harmonic-poincare-hopf-lp/lean/HarmonicPoincareHopf/PoincareHopf.lean` (431L)
10. `rigid_pr27/studies/harmonic-poincare-hopf-lp/lean/HarmonicPoincareHopf/SphericalHarmonics.lean` (714L)
11. `rigid_pr27/studies/harmonic-poincare-hopf-lp/lean/HarmonicPoincareHopf/Krawczyk.lean` (998L)
12. `rigid_pr27/studies/harmonic-poincare-hopf-lp/lean/HarmonicPoincareHopf/ExactArith.lean` (1642L)
13. `rigid_pr27/studies/harmonic-poincare-hopf-lp/python/verify_harmonic_krawczyk.py` (482L)
14. `rigid_pr27/studies/harmonic-poincare-hopf-lp/tests/test_mutations.py` (381L)
15. `rigid_pr27/studies/harmonic-poincare-hopf-lp/python/harmonic_lp_solver.py` (1565L)
16. `rigid_pr27/studies/harmonic-poincare-hopf-lp/c/harmonic_cert.c` (2071L)
17. `rigid_pr27/studies/harmonic-poincare-hopf-lp/certificates/d5_deg0_c1.json` (2181L)
18. `rigid_pr27/studies/harmonic-poincare-hopf-lp/certificates/d6_deg_minus1_c1.json` (2403L)
19. `rigid_pr27/studies/harmonic-poincare-hopf-lp/certificates/d6_deg_plus1_c1.json` (2403L)
20. `rigid_pr27/studies/harmonic-poincare-hopf-lp/certificates/d6_ico_plus11_c1.json` (2421L)

## Mandatory Audit Checklist
Inspect and report concrete `file:line` evidence for every item:

1. **Lean 4.36.0 Pure-`Init` Mathematical Soundness:**
   - Verify `lean-toolchain` (`v4.36.0`), zero external packages (`"packages": []` in `lake-manifest.json`), and zero imports outside `Init`/project modules.
   - Verify ZERO `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `csimp`, `partial`, or macro/elaborator escapes.
   - Check theorem count and `#print axioms` coverage (compare claimed `288 []` in README/CI against actual theorems and axiom-audit mechanism).
   - Deeply scrutinize non-vacuity and mathematical strength of the core theorems in `PoincareHopf.lean`, `SphericalHarmonics.lean`, `Krawczyk.lean`, and `ExactArith.lean`:
     - Are the Poincare-Hopf index-lock theorems genuinely non-vacuous and mathematically accurate (no trivial/degenerate hypotheses, no unproved axioms hidden in definitions)?
     - Are the Krawczyk operator / contraction / Newton-Krawczyk existence & uniqueness theorems sound, with proper sign/norm/interval bounds?
     - Do the spherical harmonics identities match exact algebra without tautologies?

2. **Python & C11 Exactness and Mutation Integrity:**
   - Verify ZERO bare `assert` statements in verification and test code (or flag any occurrences with exact `file:line`).
   - Verify ZERO floating-point arithmetic in exact certification/verification paths (`verify_harmonic_krawczyk.py`, `harmonic_cert.c`, `test_mutations.py`). If `harmonic_lp_solver.py` uses floats for heuristic search/LP solving before exact rational certification, check whether that boundary is strictly isolated and transparently disclosed in `README.md`.
   - Check C11 (`harmonic_cert.c`) for integer overflow safety, exact big-integer or checked arithmetic, strict JSON parsing (rejecting floats/NaN/trailing garbage/overflows), memory safety, and exact parity with the Python verifier.
   - Audit `tests/test_mutations.py` (`47/47` claimed mutants): verify exact mutant count, ensure every mutant is distinct, non-tautological, and tests genuine failure modes rather than trivial wrapper errors.

3. **Honest Scope, Numerical Reconciliation & Prior Art:**
   - Reconcile every numerical claim in `README.md` against `experiment_summary.json`, the 4 certificate JSONs, Lean files, Python, and C11.
   - Specifically verify honest scope disclosure of the empirical plateau (`35-37/125` vs Kintali `83/125`) — confirm no overclaiming or hidden cherry-picking.
   - Check prior-art citations and novelty framing for accuracy and honesty.

4. **Public Hygiene & CI Workflow Security:**
   - Scan all files for: internal tracking/experiment/protocol IDs, local filesystem paths (`/home/`, `/Users/`, `/mnt/`, `/root/`), automated assistant/company/tool attribution strings, secrets/tokens/private URLs, or binary weights.
   - Audit `.github/workflows/harmonic-poincare-hopf-lp.yml`: action pinning (SHA vs tag), `permissions`, `timeout-minutes`, Lean toolchain/hash verification, C11 sanitizers/warnings, Python isolated-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`), and clean-tree checks.

## Required Output Format
Provide a crisp, structured report with:
- **VERDICT:** One of `PASS`, `PASS_WITH_NITS`, or `FAIL`
- **Coverage Summary:** Exact files and line ranges read
- **Section 1: Lean 4.36.0 Mathematical Soundness & Non-Vacuity**
- **Section 2: Python & C11 Exactness & Mutation Audit**
- **Section 3: Honest Scope & Cross-File Numerical Reconciliation**
- **Section 4: Public Hygiene & CI Audit**
- **Findings List:** Every issue explicitly tagged `[BLOCKER]`, `[NIT]`, or `[NOTE]` with exact `file:line` citations.

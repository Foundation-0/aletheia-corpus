You are an independent read-only technical auditor performing a rigorous, end-to-end review of a mathematical software pull request located under `math0_pr103/` in the current working directory.

You ONLY have the `read_file` tool (no shell/bash tool). Issue parallel `read_file` calls to inspect ALL 13 files 100% end-to-end (every single line of every file; read `HammingH34Equitable.lean` in 4 contiguous slices of ~1,000 lines each so nothing is truncated or skipped).

## Target File Manifest (13 files under `math0_pr103/`)
1. `math0_pr103/.github/workflows/hamming-h34-equitable-ci.yml` (200L)
2. `math0_pr103/studies/hamming-h34-equitable-partition/.gitignore` (7L)
3. `math0_pr103/studies/hamming-h34-equitable-partition/lean-toolchain` (1L)
4. `math0_pr103/studies/hamming-h34-equitable-partition/lakefile.toml` (7L)
5. `math0_pr103/studies/hamming-h34-equitable-partition/lake-manifest.json` (5L)
6. `math0_pr103/studies/hamming-h34-equitable-partition/README.md` (87L)
7. `math0_pr103/studies/hamming-h34-equitable-partition/VerifyAxioms.lean` (190L)
8. `math0_pr103/studies/hamming-h34-equitable-partition/axiom_audit.log` (188L)
9. `math0_pr103/studies/hamming-h34-equitable-partition/certificate.json` (240L)
10. `math0_pr103/studies/hamming-h34-equitable-partition/hamming_h34_equitable_verify.py` (827L)
11. `math0_pr103/studies/hamming-h34-equitable-partition/test_hamming_h34_equitable.py` (316L)
12. `math0_pr103/studies/hamming-h34-equitable-partition/src/hamming_h34_cert.c` (752L)
13. `math0_pr103/studies/hamming-h34-equitable-partition/HammingH34Equitable.lean` (3954L)

## Mandatory Audit Checklist
Inspect and report concrete `file:line` evidence for every item:

1. **Lean 4.36.0 Pure-`Init` Mathematical Soundness:**
   - Verify `lean-toolchain` (`v4.36.0`), zero external packages (`"packages": []` in `lake-manifest.json`), and zero imports outside `Init`/project modules.
   - Verify ZERO `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `csimp`, `partial`, or macro/elaborator escapes.
   - Verify `VerifyAxioms.lean` and `axiom_audit.log` reconcile exactly with `HammingH34Equitable.lean` (`188 []` theorems claimed — check exact count, duplicates, missing theorems, and whether every line in `axiom_audit.log` reports zero axioms).
   - Deeply scrutinize the core mathematical proofs in `HammingH34Equitable.lean` for non-vacuity and rigor:
     - Does the definition of the Hamming graph `H(3,4)` and an equitable partition into 21 blocks faithfully formalize the standard mathematical definition (no vacuous hypotheses, no hidden extra assumptions)?
     - Audit the central contradiction `S_{≡0 (mod 3)} >= 48` vs `<= 24` (or exact bounds proven in the file): check every step connecting eigenvalue/quotient/line-intersection/congruence counts to the impossibility of a 21-block equitable partition of `H(3,4)`.
     - Audit the `k=1,2,3,4` phase diagram theorems (existence witnesses where claimed + impossibility theorems where claimed): are constructive witnesses genuinely checked to be equitable partitions with the stated quotient matrices, and are impossibility statements genuinely non-vacuous?

2. **Python & C11 Exactness and Mutation Integrity:**
   - Verify ZERO bare `assert` statements across `hamming_h34_equitable_verify.py` and `test_hamming_h34_equitable.py` (flag any occurrence with exact `file:line`).
   - Verify ZERO floating-point arithmetic in both Python and C11 exact verification paths (and note if any float appears anywhere, e.g., timing/benchmarking).
   - Audit `src/hamming_h34_cert.c` for overflow safety, strict JSON/integer parsing, memory safety, and exact mathematical equivalence with the Python verifier and Lean definitions.
   - Audit `test_hamming_h34_equitable.py` (`50/50` claimed mutants): verify exact mutant count, ensure every mutant is distinct, non-tautological, and exercises genuine verifier checks.

3. **Honest Scope, Numerical Reconciliation & Prior Art:**
   - Reconcile every theorem, bound, witness, quotient matrix, and statistic across `README.md`, `certificate.json`, `HammingH34Equitable.lean`, `VerifyAxioms.lean`, `axiom_audit.log`, `hamming_h34_equitable_verify.py`, `test_hamming_h34_equitable.py`, and `src/hamming_h34_cert.c`.
   - Check prior-art citations and scope claims for precision and honesty (zero overclaiming).

4. **Public Hygiene & CI Workflow Security:**
   - Scan all 13 files for: internal tracking/experiment/protocol IDs, local filesystem paths (`/home/`, `/Users/`, `/mnt/`, `/root/`), automated assistant/company/tool attribution strings, secrets/tokens/private URLs, or binary weights.
   - Audit `.github/workflows/hamming-h34-equitable-ci.yml`: action pinning (SHA vs tag), `permissions`, `timeout-minutes`, Lean toolchain/SHA-256 verification, `leanchecker --fresh` or axiom check, C11 sanitizers/warnings, Python isolated-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`), and clean-tree checks.

## Required Output Format
Provide a crisp, structured report with:
- **VERDICT:** One of `PASS`, `PASS_WITH_NITS`, or `FAIL`
- **Coverage Summary:** Exact files and line ranges read
- **Section 1: Lean 4.36.0 Mathematical Soundness & Non-Vacuity**
- **Section 2: Python & C11 Exactness & Mutation Audit**
- **Section 3: Honest Scope & Cross-File Numerical Reconciliation**
- **Section 4: Public Hygiene & CI Audit**
- **Findings List:** Every issue explicitly tagged `[BLOCKER]`, `[NIT]`, or `[NOTE]` with exact `file:line` citations.

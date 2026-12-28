# AUDIT FLASH VERDICT

VERDICT: PASS_WITH_PR_COPY_FIXES

## Gate Summary

| Gate | Name | Result | Detail |
|---|---|---|---|
| 1 | Hygiene, Privacy & apros | PASS | 0 /home/ paths, 0 secrets, 0 Co-Authored-By, 0 model/vendor/CLI names, 0 internal IDs. verify_apros_gate.py: 0 failures, 0 warnings. |
| 2 | SHA256SUMS Integrity | PASS | 29/29 OK. Zero binaries, .o, .lake, __pycache__, .olean, .ilean. 30 files total (29 + SHA256SUMS). |
| 3 | Lean Fresh Verification & Axiom Audit | PASS | 0 sorry/admit/axiom/native_decide/unsafe. Init-only imports. lake build --wfail: 11 jobs OK. leanchecker --fresh: Dist.Basic exit 0, Dist.Witness61 exit 0, Dist exit 0. #print axioms: subsets of {propext, Classical.choice, Quot.sound} only. Deliverable left pristine. |
| 4 | Python R4 Parity & Zero Bare Asserts | PASS | 0 bare asserts (AST scan). All 3 interpreter modes (-I -B, -I -O -B, -I -B -W error) exit 0 with identical stdout hashes matching shipped interpreter_modes.txt (b91ef12b36b515d7, 599a798ac0ea14b7). |
| 5 | C++ -Wall -Wextra -Werror & Overflow Pre-Check | PASS | g++ -std=c++17 -O3 -Wall -Wextra -Werror clean. Line-by-line: only signed ints are argc and pmax (comparison-only). All index arithmetic uses size_t/u64. No signed-to-unsigned widening multiplications. No buffer overflow risks. |
| 6 | Independent Mathematical Witness Check | PASS | Independent script (written from scratch): 17/17 checks pass. H_X H_Z^T = 0, row weight 8, H_X v = 0, H_Z x = 0, wt(v)=19, wt(x)=99, |v cap x|=3 (odd), ranks 244/244, k=122, v spans all 10 blocks. Block distribution matches report exactly. P=127 orthogonality confirmed. Law-4 scope statements honest. |
| 7 | PR-Readiness Checklist | PASS_WITH_FIXES | Deliverable files are clean. Two PR-copy fixes required (see below). |

## Gate 7: PR-Readiness for studies/pair-deleted-4x10-noncofactor-obstruction/

### File List (30 files, all clean)

```
cpp/isd.cpp
data/code_P127.txt
data/code_P61.txt
data/witness_codes_A.json
lean/Dist/Basic.lean
lean/Dist/Data61.lean
lean/Dist.lean
lean/Dist/Witness61.lean
lean/lakefile.toml
lean/lake-manifest.json
lean/lean-toolchain
py/build_codes.py
py/certify.py
README.md
reproduce.sh
results/certificate_P61.json
results/interpreter_modes.txt
results/isd_P127_Z_full.txt
results/isd_P127_Z_s5.txt
results/isd_P127_Z_s6.txt
results/isd_P127_Z_s7.txt
results/isd_P61_X_full.txt
results/isd_P61_Z_full.txt
results/isd_P61_Z_s5.txt
results/isd_P61_Z_s6.txt
results/isd_P61_Z_s7.txt
results/lean_axioms.txt
results/leanchecker.txt
results/witness_codes.json
SHA256SUMS
```

### Required PR-Copy Fixes

1. **Lean toolchain version mismatch**: The deliverable uses `leanprover/lean4:v4.37.1`
   but all existing studies in the target repo use `leanprover/lean4:v4.36.0` and the
   shared CI installs 4.36.0. **Fix**: Either (a) change `lean/lean-toolchain` to
   `leanprover/lean4:v4.36.0` and re-verify the Lean build, or (b) add a study-specific
   CI workflow that installs 4.37.1. Option (a) is simpler and consistent with the repo.

2. **Study-specific CI workflow needed**: The target repo triggers study-specific CI
   via path-filtered workflows (e.g., `qldpc-exact-certifier-ci.yml`). A new workflow
   file (e.g., `.github/workflows/pair-deleted-4x10-noncofactor-ci.yml`) must be added
   that triggers on `studies/pair-deleted-4x10-noncofactor-obstruction/**` and runs
   the hygiene + build + verify pipeline. Without this, the general CI may not
   exercise the new study's code.

3. **SHA256SUMS regeneration**: After any copy modifications (especially fix #1),
   regenerate `SHA256SUMS` inside the study directory.

4. **CodeQL Note**: The repo's CodeQL workflow analyzes Python and Actions only
   (not C++). The Python files are clean (0 asserts, no secrets, no path leaks).
   The C++ file will not trigger CodeQL cpp queries. No CodeQL-specific fixes needed.

### CI Green Checklist

- [x] No /home/ or /Users/ paths in any file
- [x] No secret patterns (hf_, ghp_, gho_, github_pat_, sk-, AKIA)
- [x] No ELF binaries, .o, .olean, .ilean, .lake, __pycache__, .pyc
- [x] No CRLF line endings
- [x] No symlinks
- [x] Zero bare `assert` in .py files (AST-verified)
- [x] No internal IDs (V22, V23, V25, OPUS56, LOCAL, CLOUD, EXP-Q, LPI-, SOP-, CS-, Track S, sprint_dec)
- [x] No model/vendor/CLI names
- [x] apros gate: 0 failures, 0 warnings
- [ ] Lean toolchain aligned to 4.36.0 (FIX REQUIRED)
- [ ] Study-specific CI workflow added (FIX REQUIRED)
- [ ] SHA256SUMS regenerated after fixes (FIX REQUIRED)

## Independent Verification Details (Gate 6)

The auditor wrote a standalone Python script (since deleted) that rebuilt H_X and H_Z
from the raw monomial matrices in `results/witness_codes.json` and verified:

| Check | Result |
|---|---|
| H_X row weight = 8 | PASS |
| H_Z row weight = 8 | PASS |
| H_X * H_Z^T = 0 (all 244x244 row pairs) | PASS |
| H_X * v = 0 | PASS |
| H_Z * x = 0 | PASS |
| wt(v) = 19 | PASS |
| wt(x) = 99 | PASS |
| \|v cap x\| = 3 | PASS |
| \|v cap x\| odd | PASS |
| v coordinates in [0, 610), distinct | PASS |
| x coordinates in [0, 610), distinct | PASS |
| v spans all 10 column blocks | PASS |
| rank(H_X) = 244 | PASS |
| rank(H_Z) = 244 | PASS |
| k = 122 | PASS |
| P=127: H_X H_Z^T = 0 | PASS |
| P=127: row weight 8 both sectors | PASS |

Block distribution of v matches the report exactly:
0:{46}, 1:{17,43}, 2:{47}, 3:{24,33,50,54}, 4:{4,48}, 5:{16}, 6:{27,31}, 7:{41}, 8:{54}, 9:{8,12,33,37}

## Law-4 Scope Honesty

The README and report honestly state:
- All distance figures are upper bounds; no lower bound is claimed for any instance.
- Only the P=61 Z-logical is Lean-certified; the X-logical is not.
- The sparse-rows-to-indicator-function link in Lean is not formalised (standard identification).
- P=127 needs stronger search (Stern/Dumer) or exact lower-bound methods; d >= 25 is NOT established.

These scope statements are accurate and honest.

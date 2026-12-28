# Blinded 7-gate audit verdict: CodingHomology study

Auditor: independent, blinded. Target: deliverable/ (read-only source; all builds run on a
throwaway copy under /tmp, deleted after the audit). CPU-only throughout; GPU never touched.
Cross-checked against the sealed receipt; every count below was recomputed independently.

| Gate | Check | Independent result |
|---|---|---|
| 1 | Manifest and hygiene | sha256sum -c: 50/50 files OK (51 files on disk incl. SHA256SUMS). 0 .lake/, __pycache__, .pyc, ELF/weights (only 3 shebang scripts), 0 /home/ paths, 0 tracking IDs, 0 vendor/agent names, 0 em dashes. 0 word-boundary sorry/admit/axiom/unsafe/implemented_by/extern/native_decide in .lean |
| 2 | Clean Lean build | lean-toolchain = leanprover/lean4:v4.37.1; lakefile + lake-manifest: 0 external packages. lake build --wfail: exit 0, 77 jobs, 0 warnings |
| 3 | leanchecker + axioms | leanchecker --fresh -v CodingHomology: exit 0. Own environment walk over all constants: 0 declared axioms, 0 unsafe/partial, 0 forbidden axiom dependencies. Fresh #print axioms on all 928 theorems: 928 reports, 15 axiom-free, 913 use only propext/Classical.choice/Quot.sound, 0 forbidden; per-theorem sets identical to the stored receipt (3 lines differ only by line-wrap whitespace). Source-level theorem count by independent regex: 928 = 617 theory + 311 suite |
| 4 | Python verifier + parity | AST scan: 0 asserts, 0 floats, stdlib-only imports (json/sys/itertools/math + test-side ast/collections/copy/hashlib/importlib/pathlib/random/re/subprocess), 0 genuine shadowed nested loop vars (one throwaway `_` comprehension, outer `_` never read). 3 modes (-I -B, -I -O -B, -I -B -W error): exit 0, byte-identical stdout sha256 9470a535... matching the receipt, 0 __pycache__. Certificates: 134 genuine / 108 tampered / 77 malformed. Test harness: exit 0, 14,888 small-case checks, 3 modes identical, mode_checks.json reproduced. Mutation parity: 4 batches x 300 = 1200/1200 kernel-confirmed Lean==Python verdicts incl. fault order; distribution 191 accepted / 698 rejected / 311 refused, matching the receipt. Zero-shared-code spot checks written from scratch, all pass: (a) Hamming [7,4,3] weights {0:1,3:7,4:7,7:1} MacWilliams-dual to simplex {0:1,4:7}; (b) no binary [4,2,3] (exhaustive over 2x4 generators), U(2,4) ternary-not-binary; (c) Fano det=2 minor (cols 3,5,6): 0 mod 2, nonzero over F3/Q, F7 binary-only, F7^- not binary, Tutte regular = binary ∩ ternary confirmed on examples; (d) hypergraph product H_X H_Z^T = 0 on a nontrivial pair; toric L=2 [[8,2,2]] and L=3 [[18,2,3]] with k=2 verified by rank and enumeration |
| 5 | Static security | No shell=True, pickle, eval, exec, yaml.load, bare except, or temp-file usage (AST-verified); subprocess uses list args only; the only eval/exec/pickle strings sit inside the AST detector itself |
| 6 | Prose gate | verify_apros_gate.py --dupes --strict on README.md, FINDINGS.md, REPORT.md: each PASS, 0 failure(s), 0 warning(s) |
| 7 | Recursive Why-Peel | Written (79 lines): labels stripped to bare operators, T1-T4 sieve applied layer by layer to certified bedrock (kernel recheck + axiom audit), det=2 / Witt-carry mod-p^2 bridge made explicit, 2 next-wave unlocks proposed |

Blockers: None.

Minor observations (non-blocking): (i) the stored axioms receipt wraps 3 long lines differently
from a fresh #print axioms run; content identical after whitespace normalization. (ii) One
list comprehension reuses the throwaway name `_` inside an outer `for _` loop whose variable is
never read; not a genuine shadowing defect. (iii) 8 of the 77 malformed inputs are tested in
Python only (disclosed in the receipt's own Limits section).

VERDICT: PASS

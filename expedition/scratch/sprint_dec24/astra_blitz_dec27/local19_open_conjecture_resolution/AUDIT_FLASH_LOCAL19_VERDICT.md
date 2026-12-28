# AUDIT FLASH — LOCAL19 Verdict

**Target:** `local19_open_conjecture_resolution/deliverable` (116 Hamming covering-code lower bounds)
**Auditor:** Independent blinded verification | **Date:** 2026-12-27
**SHA-256 of `deliverable/SHA256SUMS`:** `654f9d4db9332ac943697ec63cfda464a9c4665e2994f9ba94b3512f274d328c`

## 7-Point Checklist

| # | Check | Result | Detail |
|---|-------|--------|--------|
| 1 | Checksum & clean-tree | **PASS** | `sha256sum -c` RC=0 (20/20 files); 0 `.lake/`/`__pycache__`/`.pyc`/`.o`/`.html` |
| 2 | Independent math audit | **PASS** | Zero-shared-code Python re-derivation: all 116 bounds strictly exceed baselines; both certificate inequalities hold for all s,a,b; radius dist {2:61, 3:40, 4:14, 5:1}; spot-checks K₅(9,3)≥355, K₁₇(8,4)≥1866, K₂₁(8,2)≥3635595, K₂₁(8,4)≥4212 all confirmed |
| 3 | Oracles (3 modes + corruption) | **PASS** | C++ RC=0; Python `-I -B`/`-I -O -B`/`-I -B -W error` all RC=0 with identical output; 4/4 corruption tests rejected by both checkers; search.py reproduced 116 certificates; instances.py matched 116 Lean theorems |
| 4 | Lean 4.37.1 + leanchecker | **PASS** | toolchain `v4.37.1`; `import Init` only (0 Mathlib, 0 sorry, 0 axiom); `lake build --wfail` RC=0; all 118 `#print axioms` report zero axioms; `leanchecker --fresh -v Cubes` RC=0 |
| 5 | Prose gate + hygiene | **PASS** | `verify_apros_gate.py --dupes --strict`: 0 failures, 0 warnings; 0 hits for `/home/`, `/Users/`, internal IDs, secrets in source files |
| 6 | Clean teardown | **PASS** | Sandbox `$HOME/.cache/aletheia-snaps/audit_covering116/` fully removed; source `deliverable/` re-verified RC=0 untouched |
| 7 | Verdict receipt | **PASS** | This file |

## Verdict: **7/7 PASS**

No defects found. The submission's mathematical argument (3-free-coordinate weighted counting with bilinear score bound), all 116 numerical certificates, the Init-only Lean 4.37.1 formalisation (zero axioms), both independent oracles, corruption rejection, prose hygiene, and clean-tree integrity all withstand adversarial scrutiny.

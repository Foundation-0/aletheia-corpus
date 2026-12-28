# Independent Blinded Verification Audit — Verdict Receipt
Auditor: independent adversarial pass, zero shared code with either submission.
Env: `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`. Sandbox
`~/.cache/aletheia-snaps/audit_matmul_qldpc80/` created, used, `chmod -R u+w`,
fully deleted; both source `deliverable/` folders re-verified untouched after
teardown (A `21/21 OK`, B `59/59 OK`, zero build junk left behind).
SHA-256 of manifests: A `SHA256SUMS` = `08ec937b925933aa1fe7258f91ab39070eb7f9762fecd7dc7967a79f58902f69`;
B `SHA256SUMS` = `e7e3ad48f5ff312d47f1debaa2d5a325da0992f7d8bea645f3f5b6637ddaa8e1`.
## Package A — 3x3 symmetric MatMul (15p/47a over Z, 15p/44a over F2): 7/7 PASS

| # | Check | Result |
|---|-------|--------|
| 1 | Archive/checksum integrity | PASS — sandbox `21/21 OK`; tar.gz extracts byte-identical to `deliverable/` (`diff -r` clean), extracted `21/21 OK`; zero `.lake/`/`__pycache__`/`.pyc`/`.o`/`.html` |
| 2 | Independent exact algebra & circuits | PASS — own fresh Python verifier: integer 15 products, 47 additions (13+13+21), 115 nonzeros; binary 15 products, 44 additions (12+12+20), 122 nonzeros; all 324 tensor coordinates agree for both (published reference also: 48 additions, 108 nonzeros, 324/324); exhaustive 4096/4096 binary pairs over F2 (both formulas); 10000/10000 random integer pairs over Z; all 3 gate stages reproduce declared words |
| 3 | Submission oracles & corruption rejection | PASS — C++17 `verify.cpp` (`-O3 -Werror`) RC=0 (324 coords, 47/44/48 gates, 115/122/108 nonzeros, all mutations rejected); `packed.py`+`reverse.py` RC=0 in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), byte-identical outputs; auditor's own corruptions (flipped coefficient, altered gate) rejected RC=1 (Python) / RC=134 (C++) |
| 4 | Lean 4.37.1 clean rebuild | PASS — `v4.37.1`, `import Init` only, 0 Mathlib, 0 `sorry`, 0 custom `axiom`; `lake build --wfail` RC=0; `#print axioms`: only standard (`propext`, `Classical.choice`, `Quot.sound`) or none (6 axiom-free); `leanchecker --fresh -v Symmetric` RC=0 |
| 5 | Honest scope | PASS — README/REPORT state minima are over the searched finite family; global additive optimality remains open |
| 6 | Prose gate | PASS — `verify_apros_gate.py --dupes --strict` on 4 Markdown files: 0 failures, 0 warnings |
| 7 | Hygiene scan | PASS — 0 hits for `/home/`, `/Users/`, `LOCAL31`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`, secrets |

## Package B — 14 break-80 CSS qLDPC records: 7/7 PASS

| # | Check | Result |
|---|-------|--------|
| 1 | Archive/checksum integrity | PASS — sandbox `59/59 OK`; `deliverable.tar.gz` byte-identical, extracted `59/59 OK`; `challenge-codes.zip`: 14 valid JSONs, byte-identical to `data/codes/`, 0 personal/internal identifiers; zero build junk |
| 2 | Independent CSS verification (all 14) | PASS — own fresh Python verifier on `data/codes/`: `H_X H_Z^T == 0 (mod 2)` (0 bad pairs, all 14); max row weight `<= w` both sectors; `k = n - rank_F2(H_X) - rank_F2(H_Z)` exact for all 14; both witnesses per code: `H_other x = 0`, `x not in rowspace(H_self)`, `wt == d`, `exact`; `kd^2/n` fractions confirmed: 3159/38=83.13, 6399/77=83.10, 289/5=57.80, 256/5=51.20, 36.00, 169/12=14.08, 144/11=13.09 |
| 3 | Submission oracles & C++ spot-checks | PASS — `oracle.py` (exhaustive distance search) RC=0 in all 3 modes, byte-identical, matches `results/python.csv` (dx=dz=d all 14); `tamper.py` negative tests RC=0 in all 3 modes matching `results/negative.csv`; C++17 `prove.cpp` (`-O3 -mpopcnt -Werror`) spot-checks: 484-44-12 (0.0s), 612-68-18 (6.8s), 608-156-18 (5.6s), all RC=0, exact distance certified, witnesses match JSON (12.4s total < 3 min); auditor's corruptions (broken commutation, short witness) rejected RC=1 |
| 4 | Lean 4.37.1 clean rebuild | PASS — `v4.37.1`, `import Init` only, 0 Mathlib, 0 `sorry`, 0 custom `axiom`; `lake build --wfail` RC=0; `#print axioms`: only standard subsets, 14 axiom-free; `leanchecker --fresh -v CyclicChecks` RC=0 |
| 5 | Honest scope | PASS — README bounds claims to the 2026-12-27 qecchallenge.com snapshot; METHODS.md states Lean does not replay the search trees (Lean: commutation/weights/dimension/witnesses/scores; C++/Python: numerical exclusions) |
| 6 | Prose gate | PASS — `verify_apros_gate.py --dupes --strict` on 3 Markdown files: 0 failures, 0 warnings |
| 7 | Hygiene scan | PASS — 0 hits for `/home/`, `/Users/`, `LOCAL32`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`, secrets |
## Defects found

None. No discrepancy in any count, coordinate, rank, witness, fraction,
checksum, axiom dependency, or hygiene scan. Both packages: **7/7 PASS**.
Scope note (not a defect): distance *minimality* is certified by the
submissions' two independent exhaustive searches, re-run here via their
oracles (3 modes each) and C++ spot-checks; the auditor's own zero-shared-code
verifier independently confirmed all witness algebra, commutation, ranks,
weights, and scores exactly for all 14 codes.

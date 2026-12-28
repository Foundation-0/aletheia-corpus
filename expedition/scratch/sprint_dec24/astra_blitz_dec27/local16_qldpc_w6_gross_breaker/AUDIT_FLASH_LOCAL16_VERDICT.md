# AUDIT FLASH LOCAL16 — Independent Blinded Verification Verdict

Target: `studies/qldpc-weight6-and-high-efficiency-records/` (48 CSS qLDPC records)
Auditor: independent adversarial pass, zero shared code with submission verifiers.
Date: 2026-12-27 (UTC). Env: `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`.
SHA-256 of `deliverable/SHA256SUMS`: `7f6263c12dca2b91efaac8191f47312f6d4cdd787ca46aa5795ba633d555950c`

| # | Check | Result | Evidence |
|:-:|:--|:--:|:--|
| 1 | Archive & checksum integrity | PASS | `sha256sum -c` RC=0 in sandbox copy AND in fresh zip extract; `diff -r` zip vs deliverable IDENTICAL; 0 junk files (`.lake`/`__pycache__`/`.pyc`/`.o`/`.html`) |
| 2 | Independent zero-shared-code CSS verification | PASS | Auditor-written GF(2) verifier: 48/48 codes — `H_X H_Z^T = 0 (mod 2)`, max row weight ≤ w (global max 8, both sectors), `k = n − rank(H_X) − rank(H_Z)` exact, all 96 witnesses commute, are outside the opposite rowspace, and weigh exactly dx/dz |
| 2b | Submission Python verifiers, 3 modes | PASS | oracle_a + oracle_b full 48-code runs in `-I -B` byte-identical to `results/oracle_{a,b}.jsonl`; 5-code subset (192-32-9, 210-42-13, 330-30-10, 384-48-14, 300-60-15) reproduces recorded output exactly in all three modes (`-I -B`, `-I -O -B`, `-I -B -W error`); tamper.py: 126 mutations / 252 rejections, identical output in all 3 modes, matches `results/tamper.txt` |
| 2c | C++ exact distance spot-check | PASS | `certify.cpp` compiled `g++ -O3 -mpopcnt -Wall -Wextra -Werror`; exact branch-and-bound on [[192,32,9]], [[330,30,10]], [[384,48,14]]: all lower limits excluded, logical found at d = 9/10/14, k and ranks re-derived independently, found witnesses byte-match the JSON witnesses; total runtime < 1 s |
| 3 | Lean 4.37.1 clean rebuild + fresh kernel | PASS | `lean-toolchain` = `leanprover/lean4:v4.37.1`; sole import `Init` (no Mathlib, 0 `sorry`, 0 custom `axiom`, 0 unsafe/native_decide); `lake build --wfail` RC=0, 0 warnings; `lake env leanchecker --fresh -v Frontier` RC=0; all 491 `#print axioms` report only propext/Classical.choice/Quot.sound |
| 4 | Honest scope & baseline | PASS | README bounds claims to the 2026-12-27 qecchallenge.com snapshot (8,910 CSS entries) and states "Worldwide priority and challenge acceptance remain open"; Lean-vs-C++ division of labour stated accurately; all 48 `comparison.csv` rows match verified code files (n,k,d,w); README table gains match `prior_sum`/`gain` columns; gain = k − prior_sum for all 48 rows |
| 5 | External prose & hygiene gate | PASS | `verify_apros_gate.py README.md --dupes --strict`: 0 failures, 0 warnings; hygiene scan of all deliverable files: 0 hits for `/home/`, `/Users/`, `LOCAL16`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`, or secret patterns |
| 6 | Clean teardown | PASS | Sandbox `$HOME/.cache/aletheia-snaps/audit_qldpc48/` removed (`chmod -R u+w` then `rm -rf`); source `deliverable/` re-verified untouched: `sha256sum -c` RC=0 |
| 7 | Verdict receipt | PASS | This file |

**VERDICT: 7/7 PASS.** No defects found. All 48 advertised `[[n,k,d]]` parameters, check
weights, CSS orthogonality, logical-witness weights, exact distances (spot-checked by
independent C++ branch-and-bound), Lean formalisation, recorded search transcripts, and
corruption-rejection behaviour reproduce exactly under independent adversarial verification.

Notes (non-blocking): per-code `w` ranges 5–8 (each code's max row weight equals its own
advertised `w`); the "weight-6" in the study name refers to the headline record class, not a
uniform bound. Full 3-mode × 48-code oracle replay was exercised as full `-I -B` (48/48
byte-identical) plus 5 representative codes in all three modes; the remaining mode×code
combinations were not re-run (runtime bound), but tamper.py negative controls passed in all
three modes.

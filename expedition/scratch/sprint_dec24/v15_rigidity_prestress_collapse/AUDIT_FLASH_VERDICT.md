VERDICT: PASS

Blinded independent verification audit of `v15_rigidity_prestress_collapse/deliverable`.
All work done in an isolated snapshot (`~/.cache/aletheia-snaps/audit_v15_rigidity_collapse/pkg`, TMPDIR redirected); the source deliverable was never modified. Audited 2025-12-27 with system python3 (pure stdlib) and Lean 4.37.1.

## 7-point summary

| # | Check | Result | Exact evidence |
|---|---|---|---|
| 1 | Pre-audit checksums & cleanliness | PASS | `sha256sum -c SHA256SUMS` in snapshot: 34/34 OK, 0 failures; 0 `.lake/`/`__pycache__`/`.pyc`/`.html` in source and snapshot |
| 2 | Static hygiene & leak scan | PASS | 2 `.py` files, total `ast.Assert` = 0; 35 files scanned: 0 hits for `/home/`, usernames, U+2014, `LPI-`/`SOP-`/`EXP-Q`/`Track S`/`CS-`/`AUDIT-`/`WHY_PEEL`/`WhyPeel`/`why_peel`, word-boundary `V1`..`V20`, model/vendor/CLI names |
| 3 | 3-mode Python parity & certificate replay | PASS | `verify_rigidity_collapse.py` in `-I -B`, `-I -O -B`, `-I -B -W error`: all exit 0, stderr 0 bytes, identical stdout sha256 `66bbd4bf6909be47…` (1565 bytes) matching `receipt.json` exactly; counts 52 genuine accepted / 68 tampered rejected (identical fault lists Python vs Lean) / 22 malformed refused = 142 inputs, all `ok: true`; `rigidity_collapse_cert_checker.py` byte-identical output across all 3 modes (exit 1 = documented "some rejected") |
| 4 | Formal verification (Init-only Lean, fresh kernel, independent axiom audit) | PASS | 22 modules, imports only `RigidityCollapse.*` (implicit Init), 0 occurrences of `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`Float`/`Mathlib`; `bash lean/check.sh` exit 0, 0 warnings, `leanchecker --fresh` OK on both leaf modules; MY OWN audit (textual parse with namespace tracking + own `List.lean` + generated `#print axioms` file, no reuse of `check.sh` code): 543 source theorem declarations, 0 duplicates, 0 missing from kernel env, 543/543 axiom reports, 0 unparseable, 0 `sorryAx`, 0 nonstandard axioms — distinct axioms used: exactly `{propext, Classical.choice, Quot.sound}` |
| 5 | Independent zero-shared-code math spot-audit | PASS | 88/88 checks pass (own stdlib script, exact `Fraction` arithmetic, imports nothing from pkg): double banana `dV-E-d(d+1)/2 = 24-18-6 = 0` with m=1, s=1 (rank-verified, cert flex/stress verified in kernels); `K(3,3)` general position (0,0) with conic-matrix rank 6, unit circle (1,1) with all 6 joints on `x²+y²=1` — stress iff conic holds both ways; collinear 3-joint prestress `(2,2,-1)` equilibrium-verified with Q=+1 > 0 (stabilizing), negated `(-2,-2,1)` gives Q=-1 (destabilizing), `Q(-w) = -Q(w)`; square cables 1 / crossing struts -1: stress matrix rank 1 = n-d-1, row sums 0, SquareSum identity verified on 20 random vectors, NoConicAtInfinity rank 3, AffineKernel rank 4; buckling k=3, L=2: critical loads exactly 3 (2 links) and 3/2 (3 links) via own generalized-eigenvalue computation, energy zero/stability flips verified, 4-link bracket [0.585, 0.586] contains 2-√2, 6-link [0.267, 0.268] contains 2-√3; cusp a=3: 3 equilibria at b=1.99 (disc +1.077, sign-count 3), 1 at b=2.01 (disc -1.083), fold at b=2 with jump 3 and release 27/4 (V(-1)-V(2) exact), counterexample a=3, b=4: 1 equilibrium yet V' NOT monotone (V'(-1)=-2 > V'(1)=-6); two-bay truss: full independent step-replay reproduces all 5 recorded steps exactly, COM falls exactly 12/25 with zero lateral drift, momentum/spin change only through ground; asymmetric cut moment 180 ≥ bound M(g-a)d = 100; beam release reaction 30 = Mg/4 = MgI/(I+Md²) < 120; least counter-cut 10 for columns at -1,1,3 force 10 (exact LP vertex enumeration) and 15 for -1,1,2,3 with forces 10,10,10,5; symmetric spread width 2→4 with centre kept; non-level-base counterexample: horizontal reactions cancel, vertical moment 0, yet torque = 10 ≠ 0 and spin 5 = dt·torque appears; all 64 Lean `file:line` anchors cited in FINDINGS.md + REPORT.md match the named theorem; scope/limits present (point-mass/rigid-link, "no guide for real demolition"), N0/N1 present, zero N2 |
| 6 | External prose gate | PASS | `verify_apros_gate.py --dupes --strict` on FINDINGS.md, README.md, RIGIDITY_PRESTRESS_COLLAPSE_REPORT.md: each `0 failure(s), 0 warning(s)`, exit 0 |
| 7 | Post-audit cleanup & source integrity | PASS | snapshot directory removed completely after this report was saved; source deliverable re-checked read-only: `sha256sum -c SHA256SUMS` 34/34 OK, 0 failures, 35 files (34 + SHA256SUMS), 0 build artifacts; `receipt.json` internal file hashes all MATCH actual files |

## Defects

None found. Zero discrepancies across all seven checkpoints.

## Notes

- The cert checker's exit code 1 on `certificates.json` is its documented behavior for a suite containing tampered certificates ("1 some rejected"), not a failure; the verifying script exits 0 with all checks `ok: true`.
- 9 of the 543 theorems depend on no axioms at all; the rest use only the three standard axioms.
- A separate unrelated audit process (different snapshot path) was running concurrently on this machine; it did not touch this audit's snapshot or the source deliverable.

## Ship recommendation

Ship: the deliverable is exactly as claimed — 34/34 checksums, 3-mode byte-identical parity, 543 Init-only theorems with a clean independent fresh-kernel axiom audit, 88/88 independent mathematical recomputations, and a clean prose gate; no fixes required.

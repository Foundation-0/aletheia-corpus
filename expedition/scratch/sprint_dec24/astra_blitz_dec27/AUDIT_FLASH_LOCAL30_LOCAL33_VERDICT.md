# Independent Blinded Verification Audit — Verdict Receipt

Auditor: independent adversarial review (Mistral Vibe). Date: 2026-12-27.
Env: `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`. Both packages copied to a clean
sandbox (`~/.cache/aletheia-snaps/audit_dts14_ramsey7/`); no source file modified.
Sandbox fully removed (`chmod -R u+w` + `rm -rf`); both source `deliverable/` folders
re-verified untouched afterwards (A: 87/87 OK, B: 47/47 OK, 0 junk).

## Package A — 14 zero-axiom DTS(n,k) wave-2 records + 20 extensions
SHA-256 of `SHA256SUMS`: `9c901a92e47a795b73bc57d7973550bf525550d7013382dc64fd11701f453aa0`
| # | Check | Result |
|---|-------|--------|
| 1 | Archive & checksum integrity | PASS — 87/87 OK in sandbox copy and after extracting `difference-triangle-bounds.zip`; extracts byte-identical (`diff -r` clean); 0 `.lake/`/`__pycache__`/`.pyc`/`.o`/`.html` |
| 2 | Independent zero-shared-code verification | PASS — auditor-written verifier: 34 families, 539 rulers, 12,556 distinct positive differences; rulers strictly increasing from 0 with k+1 marks; family max mark equals claimed scope; all 14 improvement scopes matched exactly (270, 319, 207, 280, 421, 496, 392, 446, 496, 586, 603, 734, 671, 745 for the cells listed in the brief) |
| 3 | Submission oracles, 3 modes + corruption rejection | PASS — checks/test.py RC=0: C++17 check/replay plus sums.py/bits.py in -I -B, -I -O -B, -I -B -W error (7 runs) agree; 4,760 corruption rejections, 0 accepted; auditor spot-check: valid RC=0, corrupted INVALID RC=1 |
| 4 | Lean 4.37.1 clean rebuild, Init-only | PASS — toolchain `v4.37.1`; single `import Init`; 0 Mathlib, 0 `sorry`, 0 custom `axiom`; `lake build --wfail` RC=0, 0 warnings; all 40 `#print axioms` reports empty ("does not depend on any axioms"); `lake env leanchecker --fresh -v Rulers` RC=0 |
| 5 | Honest scope & hygiene | PASS — FINDINGS.md separates 14 improvements / 20 extensions / 34 derived OOCs, leaves optimality and priority open; verify_apros_gate.py --dupes --strict on 3 public .md: 0 failures, 0 warnings; forbidden-string and secrets scans over all 87 manifest files: 0 hits |

Package A verdict: **5/5 PASS**.

## Package B — 7 zero-axiom DS1 Rev. 18 Ramsey lower bounds + 2 separated 3-colour biclique bounds
SHA-256 of `SHA256SUMS`: `ac4aa15f261f73ad9ac2da0aa0d34ce47eba1f045e9fdda8609672cc6066dbfd`
| # | Check | Result |
|---|-------|--------|
| 1 | Archive & checksum integrity | PASS — 47/47 OK in sandbox copy and after extracting `ramsey-extensions.tar.gz`; extracts byte-identical; 0 build junk |
| 2 | Independent zero-shared-code verification | PASS — auditor-written verifier: all 8 matrices square, symmetric, irreflexive, valid alphabets; all 22 colour/target tests recomputed from scratch match counts.txt exactly with zero forbidden monochromatic copies; all 9 claimed bounds hold (R(J5,J8)>=67, R(J6,J7)>=67, R(J5,K8)>=71, R(J5,J9)>=71, R(J5,K9)>=76, R(C4,K4,K4)>=53, R(C4,C4,K4,K4)>=88, R_3(K_{2,3})>=20, R_3(K_{3,3})>=32); negative control detects a planted K4 |
| 3 | Submission oracles, 3 modes + corruption rejection | PASS — audit.py RC=0: C++17 check + sets.py/faces.py in all 3 modes (7 runs) reproduce counts.txt and reject 111 corruptions each (777 total, 0 accepted); transcript SHA-256 matches verification.txt; structure.py RC=0; auditor spot-checks: valid RC=0, truncated/planted-K4 rejected RC=1 |
| 4 | Lean 4.37.1 clean rebuild, Init-only | PASS — toolchain `v4.37.1`; imports `Init` + local modules only; 0 Mathlib, 0 `sorry`, 0 custom `axiom`; `lake build --wfail` RC=0, 0 warnings; all 9 `ramsey_*` `#print axioms` reports empty (21/21 reports empty overall); `lake env leanchecker --fresh -v Ramsey` RC=0 |
| 5 | Honest scope & hygiene | PASS — README/SOURCES.md cite DS1 Rev. 18 (§3.1 Table IIIa p. 16, §6.3.3(a) p. 64), separate the two unindexed 3-colour bounds from the seven gains, leave priority unconfirmed; verify_apros_gate.py --dupes --strict on 4 public .md: 0 failures, 0 warnings; forbidden-string (incl. LOCAL33) and secrets scans over all 47 manifest files: 0 hits |

Package B verdict: **5/5 PASS**.

## Defects found
None. No checksum mismatches, no build junk, no axioms, no `sorry`, no hygiene leaks,
no scope misrepresentation in either package. Both packages are fit for repository
publication from a verification standpoint. Optimality and publication priority remain
open claims, correctly left unasserted by both packages.

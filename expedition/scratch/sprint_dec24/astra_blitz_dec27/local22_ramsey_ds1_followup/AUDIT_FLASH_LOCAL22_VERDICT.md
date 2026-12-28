# AUDIT FLASH — LOCAL22 Verdict (independent blinded verification)

Target: `37 <= R(C4,C4,C4,K4) <= 48` and family `R(C4,C4,C4,K_{3r+1}) >= 36r+1`
Auditor: independent adversarial pass, zero shared code, sandbox `$HOME/.cache/aletheia-snaps/audit_ramsey37/` (deleted after audit).
SHA-256 of `deliverable/SHA256SUMS`: `8b27835cffe859bd8f430fdbb581002d44d5a63245603bf59740ba2b85390394`

| # | Check | Result | Evidence |
| --- | --- | --- | --- |
| 1 | Archive & checksum integrity | PASS | `sha256sum -c` 16/16 RC=0 in sandbox; tarball extracts byte-identical (`diff -r` clean); 0 `.lake`/`__pycache__`/`.pyc`/`.o`/`.html` in 17 files |
| 2 | Independent exhaustive 36-vertex verification | PASS | Own parser: symmetric 36x36, dash diagonal, entries 0-3; edge counts 84/84/84/378 (sum 630); all 58,905 4-subsets: 530,145 C4 tests (colors 1-3) + 58,905 K4 tests (color 4) = 0 violations. C++ replay byte-identical; oracles pass under `-I -B`, `-I -O -B`, `-I -B -W error`; 10 tamper cases x 7 programs = 70/70 rejected |
| 3 | Lean 4.37.1 clean rebuild + fresh kernel | PASS | `lean-toolchain` = v4.37.1; only `import Init`; no `sorry`/`axiom`/`admit`; `lake build --wfail` RC=0; `lake env leanchecker --fresh -v SquareClique` RC=0; axioms limited to propext/Classical.choice/Quot.sound; both `ramsey_lower_bound` (37<=n) and `family_lower_bound` (36r+1<=n) proved non-vacuously via explicit witness + black-join argument |
| 4 | Honest scope & citations | PASS | DS1 Rev. 18 §6.3.3(a) p. 64 verified in source PDF (sha256 9519a676… matches citations.json): entry reads `34 <= R(C4,C4,C4,K4) <= 48`; deliverable cites [34,48] correctly; upper bound 48 attributed to Lidický–Pfender/DS1; global priority explicitly left open ("coverage may be incomplete", "no priority claim for r>1") |
| 5 | External prose & hygiene gate | PASS | `verify_apros_gate.py --dupes --strict`: README/FINDINGS/REPORT all PASS, 0 failures 0 warnings; hygiene scan of all 17 files: 0 hits for `/home/`, `/Users/`, LOCAL22/LOCAL15/LPI-/SOP-/Track S/EXP-Q/AUDIT-/CS-, 0 secret patterns |
| 6 | Clean teardown | PASS | sandbox `chmod -R u+w` + `rm -rf` confirmed gone; source `deliverable/` re-verified `sha256sum -c` 16/16 RC=0 untouched |
| 7 | Verdict receipt | PASS | this file, <= 35 lines, with counts and SHA-256 above |

**VERDICT: 7/7 PASS.** No defects found. The 36-vertex colouring genuinely avoids monochromatic C4 in colors 1-3 and K4 in color 4 (independently re-verified exhaustively), the Lean proof kernel-checks clean from Init only, and the infinite family bound 36r+1 is proved. Claim `37 <= R(C4,C4,C4,K4) <= 48` is supported; exact value remains open as stated.

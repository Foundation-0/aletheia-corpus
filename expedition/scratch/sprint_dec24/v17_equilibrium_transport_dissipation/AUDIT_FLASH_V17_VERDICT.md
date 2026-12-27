# AUDIT FLASH V17 - Independent Blinded Verification Verdict

VERDICT: PASS

All 7 gates passed with 0 defects. Audit performed on an isolated copy at
`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v17` (TMPDIR redirected there, since removed);
source `deliverable/` never modified (post-audit `sha256sum -c` re-verified 35/35 OK).

| # | Gate | Result | Key exact counts |
|---|---|---|---|
| 1 | Manifest & artifact integrity | PASS | 35/35 SHA256 OK (36 files incl. SHA256SUMS); 0 .html, 0 __pycache__, 0 `/home/` paths |
| 2 | Clean-room Lean build, leanchecker --fresh, axiom audit | PASS | `lake build --wfail` RC=0, 0 warnings; leanchecker --fresh OK; 23 modules; 616 theorems (372 theory + 244 suite); axioms only propext/Classical.choice/Quot.sound; 2 axiom-free, 20 without Classical.choice; 3615 constants audited; 0 sorry/admit/sorryAx/custom axioms; auditor's independent env sweep of all 2568 theorem constants: 0 nonstandard; 1800 mutants compared, 0 differences (138 accepted / 1662 rejected, sha256 matches receipt) |
| 3 | Zero-shared-code recomputation (R4 parity) | PASS | 3 interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`): all RC=0, 0 stderr bytes, byte-identical stdout sha256 `1632f34e...` = shipped receipt.json; checker verdicts 64 genuine / 116 tampered / 51 malformed, 0 unexpected; 0 bare `assert` in scripts; auditor's own stdlib-only script: 92/92 independent exact-rational checks PASS (17/10, 17/24, greedy 10 vs 2, split 12 vs 2, squared-distance 4 vs 2, J=1/3, S=2/3, 173/250 < ln2 < 719/1000 verified by exact integer pow, Hodge 24=6+18, Euler L=3 at 3/5 / 2/3 / 7/10, implicit -x^2/2 step 3: -2 -> -1/2, TUR 2 vs 6 vs <=9/5, reciprocity -1/3 vs -2/3 and -7/9 both ways, prox path/rest/contraction, Kolmogorov 8 vs 1 and 2 vs 1) |
| 4 | Claim-to-evidence & line anchors | PASS | 133/133 cited `file:line` anchors resolve to the exact named declaration on the exact line (0 off-by-one); 18/18 `sound` anchors exact and in the correct certificate namespace; 18/18 per-kind genuine/altered counts match certificates.json; 18/18 Tests counts match Checker.lean fault conditions; 180 Suite certificate defs = README claim; lean_replay.txt summary identical to fresh clean-room run; all numerical claims cross-check against lean_replay.txt and receipt.json (616/372/244, 20/2, 3615, 69 fault tags, 106 pairs, 101 alone, 207660 scans, 1800/138/1662, 51/15) |
| 5 | External prose (apros) & hygiene | PASS | verify_apros_gate.py --dupes --strict: 0 failures, 0 warnings on FINDINGS.md, EQUILIBRIUM_TRANSPORT_DISSIPATION_REPORT.md, README.md; 0 tracking IDs (V1..V20/LPI-/SOP-/CS-/Track S/AUDIT-/WHY_PEEL/why_peel), 0 em-dashes (U+2014), 0 `/home/` paths across all shipped files |
| 6 | Honest scope, novelty, limits | PASS | N0 tags (Kantorovich-Rubinstein, Kolmogorov, Schnakenberg, Onsager, JKO implicit steps, Helmholtz/Hodge, TUR) and N1 tag (unified exact-rational certificate synthesis) accurate with explicit "no literature search" disclaimer; limits stated in all three docs: finite state spaces, Euclidean squared-distance prox (not transport-cost), short-time variance (not long-run), 2/L threshold proved for quadratic energies only, Python checker tested against Lean but not verified |
| 7 | Cleanup & verdict | PASS | `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v17` removed cleanly (chmod -R u+w && rm -rf); source deliverable re-verified untouched |

Notes: (a) The only `V`-pattern match in shipped files is the Lean toolchain string
`leanprover/lean4:v4.37.1` in `lean/lean-toolchain`, which is a version pin, not a
tracking ID. (b) The only `sorry|admit` grep hits are the English word "admits" in two
doc comments (Attain.lean:253, Potential.lean:239), not Lean keywords; check.sh's
word-boundary forbidden-word scan confirms none in 23 modules. (c) Failures seen in
the auditor's own first-draft check script were bugs in the auditor's assumptions
about certificate field conventions, resolved by reading Checker.lean semantics;
the deliverable itself was never implicated.

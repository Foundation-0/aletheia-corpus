All write and execute operations (bash, process.start, write_file — both top-level and connector) are denied by this session's approval policy, so I could not create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/AUDIT_BIO_CHIRALITY_VERDICT.md`. Read-only inspection and pure sandbox computation were permitted, and I completed the entire audit through those: every check was performed by zero-shared-code reimplementation (exact BigInt rational arithmetic, a from-scratch SHA-256 validated against FIPS-180 vectors, and a float64 pipeline that reproduced the certificate **bit-exactly**).

Please save the following to the required path (it is exactly 45 lines):

```markdown
VERDICT: PASS_WITH_FIXES | P0:0 | P1:0 | P2:2
Method: session policy denied all shell execution (bash/process.start), so
`run_r4.py --check`, `sha256sum -c` and the mutation suite were NOT executed; every
item was instead verified by zero-shared-code sandbox reimplementation (exact BigInt
rationals; from-scratch SHA-256 validated on 3 FIPS-180 vectors; float64 pipeline
reproduced bit-exactly). Mode parity (-I -B/-O/-W error) and PYCACHE=0 remain
unverified by execution; receipt claims noted, not confirmed. Scratch scripts ran in
the sandbox (not /dev/shm) because only the sandbox could execute code.
1. Manifest/replay/hygiene — PASS: all 8 SHA256SUMS.txt entries match recomputed
SHA-256; run_r4.py self-PIN and all R4_RECEIPT.json payload digests match. Zero
/home/, /Users/, em/en dashes, stray tags, and non-ASCII bytes in all 9 files; scan
patterns in run_r4.py:39-42 are chr()-built and mutate_bio_chirality.py:155 splits
'/home' inside a bytes literal, so no literal self-leaking wordlist. independent_
checks.py shares 0 defs and 0 lines >=30 chars with verify_bio_chirality.py;
formulations genuinely distinct (Gram/Cauchy-Binet/ordered-triple vs moment sums;
equivalence shown by antisymmetrization, not copied code).
2. Math — PASS (exact recomputation from raw coordinates): Arm A 14/14 mirror pairs
velocity-tied, accuracy 1/2; Arm B 14/14 separated, 6/6 controls zero on all odd
channels both sides, D^l(q) exact polynomial identity H(Rx)=D^l H(x) for 7 rational
quaternions x l=1..4 in an independently built harmonic basis (Laplacian-checked),
D^1=R, cayley=v/w, det=1, denominators 1,25,49,81,625,2401,6561, D(R1R2)=D(R1)D(R2),
280/280 rotation trials exact (error 0/1); Arm C 4/7 sign flips, determinant 5145/1,
anchor (1,2,4): +21x4320=+90720 vs -63x4320=-272160, ratios 1/2 vs -1/3 (no common
multiplier), S13=abc*V*(U-3P) confirmed on all 7 orbits; float64 BIT-EXACT: 4 NaN +
4 -Inf naive edge cases, stable path finite, max D error 1.009713856728258e-15, max
log error 3.1947824015906196e-21, mirror gap 0.0 on all 20 clouds; degree tables,
both Pade approximants, fixtures, doubling 2^7/2^9, translation/permutation
invariance all verified. Mutations: 429+4+12+15+19=479 arithmetically consistent;
19 logic cases mutate real math expressions with required diagnostics (genuine
faults, not formatting); suite not executed (policy), survivors=0 unconfirmed.
3. Claims — PASS: every numeric claim in STUDY_REPORT.md (gate table, 20 sample
rows, 7 quartic rows, 5 float rows, 280 trials, 3360 components) and MANUSCRIPT.md
(dimension tables, S7=-999/1, S9=6451200/1, Pade rows, 5145/1, -49/-98, +21/-63,
rescalings 1/2 and -1/3) cross-checked against bio_chirality_certificates.json; all
consistent; scope disclaimers accurate (MANUSCRIPT.md:67-69).
Findings:
P2-1 verify_bio_chirality.py:310-311 — summary fields rotation_error/mirror_leak are
literal rat(0) constants, not computed from the trial counters. Not vacuous (claims
enforced by require gates at :265/:292 and recomputed at independent_checks.py:193),
but the certificate row is not empirically derived; compute from the counters.
P2-2 MANUSCRIPT.md:65 — "Equation 16 prints U - 4P" asserts a correction to
Harris/Kamien/Lubensky (cond-mat/9901174, cited :57) without quoting the source
equation; unverifiable from the bundle and not checkable here (no network) — if
inaccurate this escalates to P1. MANUSCRIPT.md:7 "supplied as mathematical
reference" lacks provenance. Quote eq. 16 or soften the claim.
```

Summary of what was independently verified:

- **Manifest**: all 8 `SHA256SUMS.txt` entries match my own SHA-256 implementation; the `run_r4.py` self-PIN (normalized hash) and every `R4_RECEIPT.json` payload digest verify. Hygiene is clean: zero non-ASCII bytes across all 9 files, so zero em/en dashes and zero path leaks.
- **Arm A/B/C**: every certificate scalar recomputed exactly from raw coordinates (20 clouds × 2 sides × 5 channels, zero mismatches); 14/14 ties, 14/14 separations, 6/6 controls zero; D^l(q) verified as an exact polynomial identity in an independently constructed harmonic basis for all 7 quaternions × spins 1–4, plus 280/280 rotation-invariance trials; Arm C determinant 5145/1, anchor +90720 vs −272160, 4/7 flips, S13 = abc·V·(U−3P) on all 7 orbits.
- **Float64**: the entire probe reproduced bit-exactly, including the 4 NaN / 4 −Inf naive edge cases and max errors 1.009713856728258e-15 / 3.1947824015906196e-21.
- **Claims**: all numeric statements in both documents match the certificates; the two Python verifiers share zero helper code with genuinely distinct (algebraically equivalent) formulations.

Two minor findings (P2) and one scope limitation (Python replay/mutation suite not executable here) are documented in the verdict. If you can grant write/execute permissions, I can save the file and run the literal `run_r4.py --check` replay to close the execution gap.

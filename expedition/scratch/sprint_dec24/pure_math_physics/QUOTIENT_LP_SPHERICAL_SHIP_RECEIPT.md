# Ship Receipt: quotient-lp-bounds spherical codes exact 3-point SDP

- PR: https://github.com/Foundation-0/quotient-lp-bounds/pull/52 (number 52, state OPEN)
- Commit: 8a6970252fce62cd122ed7bcfdbbbf0882359768
- Branch: feat/spherical-codes-exact-3pt-sdp (base main)
- Target dir: studies/spherical-codes-exact-3pt-sdp/
- Files: 50 (49 sealed in SHA256SUMS + SHA256SUMS itself); total 18,244,649 bytes
- WEIGHTS=0 (no binaries, logs, pycache, BRIEF_*, weights)

## Audit fixes (all applied)

- B1: 16 seeds/*.json shipped alongside 18 certificates/*.json; manifest requires seeds when seeds/ exists; --seal validates full package; generate_spherical_codes.py replay finds seeds/ and regenerates all 18 certificates byte-identically (diff -rq clean).
- B2: manifest() re-raises Invalid unchanged (except Invalid: raise added).
- B3: all 11 non-control rows (s13, s16, s19, s21, b4, b5, b52, b6, b62, b7, b72) tagged N2_provisional in README.md, REPORT.md, PRIOR_ART_SPHERICAL_CODES.md and PR body; 7 controls (ico, cell24, e8, t15, t16, t17, t28) stay N0. Tally: 18 certificates (11x N2_provisional, 7x N0, 0x N1) + 11/11 LP obstructions. portfolio.json untouched (verification invariant kept).
- B4: s13 prior cited (Boyvalenkov-Kazakov 1995 Ex. 2b A(4,1/4)<=12; Cohn-de Laat-Leijenhorst v2 Table 1 (4,12,1/4) optimal) and s21 prior cited (BDHSS 1906.03062 LP A(4,0.44767)<=22) in both PRIOR_ART and REPORT.
- Nits: duplicate-key rejection added to check_known_codes.py JSON loader (object_pairs_hook); CdLL table numbering fixed to Tables 1-5; REPORT clarifies LP tails tested at multiples of 8 (16,24,32,32,32,24,24,16,16,16,16) vs earliest closing degrees (14,24,28,25,27,17,18,14,15,13,15).
- Rename: ASTRA41_SPHERICAL_CODES_REPORT.md -> REPORT.md; all astra/ASTRA references removed from code and prose.

## Verification results

- SHA256SUMS: 49/49 OK (sha256sum -c), filenames LC_ALL=C sorted; --seal prints SHA256SUMS OK, exit 0 (staged and fresh clone).
- 3x R4 parity (CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C; -I -B, -I -O -B, -I -B -W error): 9/9 runs exit 0, 0 stderr bytes, byte-identical stdout per script. Digests: verification.txt c0322ed201f6530dae48d3b026903c7ebd7253da6eae0a0ff73f32e3e172fab8 (1868 B), mutation_audit.txt 54b9fbdf04adeb5e9d2d0884b8a64728dedd5e4c8f68b45d5f79af550fb0b4cb (1750 B), point_checks.txt 52e68813a9789dd3591e051c8cc2ad00b7db97dc985ec5606918ca7ff105a265 (2643 B).
- Mutation audit: PASS 75 families killed. 0 survivors. Known-code checks: 0 violations. Verifier: PASS 18 certificates; LP obstructions 11/11.
- AST purity: verify_spherical_codes.py stdlib-only, 0 float literals, 0 Div, 0 asserts; mutate/check_known stdlib-only, 0 floats, 0 asserts (their few Div nodes are Path joins or exact Fraction division).
- apros gate (--dupes --strict): 0 failures / 0 warnings on staged README.md, REPORT.md, PRIOR_ART_SPHERICAL_CODES.md, staged PR body, fresh-clone copies, and re-fetched live PR body (live body byte-identical to staged except trailing newline; footer line present exactly once).
- Leak scan (staged + fresh clone): 0 hits for /home/, ASTRA/astra, LPI-, SOP-, EXP-Q, AUDIT-, KG-, CS-, vendor/model names, em/en dashes, @-mentions, secret patterns.

## Fresh-clone confirmation

Cloned branch into a second staging path: sha256sum -c 49/49 OK; --seal exit 0; 3x R4 parity 9/9 clean with transcripts byte-identical (cmp against verification.txt, mutation_audit.txt, point_checks.txt); mutate 75/75; check_known 0 violations; apros 0/0 on all three prose files and live PR body; leak scan 0 hits; WEIGHTS=0.

## Cleanup

Both staging clones ($HOME/.cache/pr_stage/quotient-lp-spherical-3pt and ...-verify) deleted after fresh-clone verification passed; scratch PR body files removed.

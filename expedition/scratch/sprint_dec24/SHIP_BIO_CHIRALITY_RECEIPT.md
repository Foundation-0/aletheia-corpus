# SHIP_BIO_CHIRALITY_RECEIPT

PR: https://github.com/Foundation-0/physics0/pull/46
Branch: feat/molecular-chirality-pseudoscalar-invariants
Commit: 8b0be7c45dad26fe81a5b3568dbfeb88787ef5a6
Target: studies/molecular-chirality-pseudoscalar-invariants/

P2-1 FIXED: rotation_error and mirror_leak now computed from actual maximums
across 280 rotation trials and 6 control / 14 mirror-pair checks in both
verify_bio_chirality.py and independent_checks.py. Both evaluate to exact 0/1.

P2-2 FIXED: MANUSCRIPT.md L7 states fixture provenance (exact rationalized
benchmark geometries embedded in the bundle). L65 no longer alleges a print
error in Harris-Kamien-Lubensky; states S13 = abc V (U - 3P) verified
algebraically across all 7 orbits with clean citation.

VERIFICATION:
- run_r4.py --check: 3 modes byte-identical stdout, empty stderr, files=10
- Mutations: 479 killed, 0 survivors (data=429, logic=19, encoding=4, prose=12, refusal=15)
- SHA256SUMS.txt: 9/9 OK; digest 3f390f259f660d436f148f978e1f69460ea7a1138e964a751962b2ab464b532d
- apros --dupes --strict: 0/0 staged (README, MANUSCRIPT, STUDY_REPORT) + 0/0 live (PR title, body)
- PYCACHE=0 in source and fresh clone
- Fresh-clone PASS: sha256sum 9/9, run_r4.py 3 modes, apros 3/3, PYCACHE=0
- Hygiene: zero internal IDs, paths, em/en dashes, @-mentions

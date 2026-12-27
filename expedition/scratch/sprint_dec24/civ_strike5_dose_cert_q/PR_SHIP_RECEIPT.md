# DoseCert-Q PR ship receipt

- Live PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/26 (OPEN, branch `feat/dose-cert-q-exact-rational-pkpd` -> `main`)
- Commit SHA: `8bb7bd834af08407b758884bdad040718f3c9f74` (16 files under `studies/dose-cert-q/`)
- Hygiene fixes applied: `R4` -> explicit interpreter modes in FINDINGS.md; `r4_sha256` -> `mode_parity_sha256` in mutation_tests.py; README.md commands now run from `studies/dose-cert-q/` (`grep -rnE '\bR4\b|r4_'` = 0 matches)
- Certificates: 9/9 ACCEPT; engine regeneration byte-identical
- Mode parity: 3/3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout, SHA-256 `a7a8de94dc7e6eb6731bbb1a649351d04efb3acf98171c93ae37fc42916c0ad5`
- Mutations: 58/58 killed, 0 false accepts, 0 crashes
- SHA256SUMS: 15 entries, `sha256sum -c` 15/15 OK, 0 `__pycache__`
- apros gate `--dupes --strict`: README.md PASS, FINDINGS.md PASS, PR body local PASS 0/0, live PR body PASS 0/0 (footer present once)
- CI: `hunt-verify` / `verify` SUCCESS (5s)

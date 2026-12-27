# ORG PR Ship Receipt: EvidCert-Q + certified kNN

- PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/27 (OPEN)
- Branch: `feat/evid-cert-q-exact-evidence-and-knn` -> `main`
- Commit: `448dd84` (41 files, +6210)
- Path: `studies/evid-cert-q/` (evid_cert_q/, certified_knn/, run_mode_parity.py, README.md, FINDINGS.md, SHA256SUMS, mode_parity_receipt.json)
- Renames: `run_r4.py` -> `run_mode_parity.py`, `R4_RECEIPT.json` -> `mode_parity_receipt.json`; zero R4 labels, zero /home/ paths, zero em-dashes, zero internal IDs, zero __pycache__, zero upstream_prs/
- Mode parity: byte-identical SHA-256 on CPython 3.12.16 + 3.14.8 across `-I -B`, `-I -O -B`, `-I -B -W error` (6/6 runs agree)
- Mutation tests: 75/75 killed, 4/4 valid accepted, 0 false accepts, 0 crashes, 0 shared function bodies
- Sharp inflation: VERIFIED, 14 witnesses; kNN oracle: VERIFIED, strict rule 0 lost of 12,090
- SHA256SUMS: 40 entries, `sha256sum -c` all OK
- apros gate `--dupes --strict`: README.md 0/0, FINDINGS.md 0/0, live PR body 0/0
- CI: `verify` (hunt-verify) SUCCESS
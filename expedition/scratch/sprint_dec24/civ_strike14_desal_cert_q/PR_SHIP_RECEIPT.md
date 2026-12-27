# PR ship receipt: DesalCert-Q -> [REDACTED_SECRET:private_org_ref]#33

- PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/33 (branch `feat/desal-cert-q`, commit 8c27181).
- Integrity: `sha256sum -c SHA256SUMS` 10/10 OK in deliverable/ and again in staged studies/desal-cert-q/.
- `python3 -I -B -W error verify_desal_certs.py` exit 0 (cert1..cert4 + manifest PASS).
- Hygiene: zero `__pycache__`, zero `/home/` paths; apros gate `--dupes --strict` 0/0 on FINDINGS.md and README.md.
- Staged 11 files under `studies/desal-cert-q/` (10 sealed + SHA256SUMS, certs/ preserved), matching PRs #28-#32 convention.
- Commit clean: no AI trailers, no `/home/` paths.
- PR body gate: 0/0 pre-post on /tmp/desal_pr_body.md; live read-back 0/0 on /tmp/desal_pr_live.md (identical but for trailing newline).
- Body states: SEC cut >= 350837/8388608 (4.18%) over 649 cells, 265273/4194304 (6.32%) centre, 131371/2097152 (6.26%) worst case; lead flux cut >= 24052925/8388608 L/(m² h); within 1/30 of 377/200 kWh/m³ floor over 2,619 cells; cliff width 7/5344; 292/292 mutations both modes (584/584), 3/3 Python modes, 0 floats, 10/10 SHA256SUMS.
- CI: `verify` check PASS (7s).
- Mutation testing not re-run per instructions; 292/292 and 3-mode parity stand sealed in ASTRA_R2_AUDIT_RECEIPT.md.

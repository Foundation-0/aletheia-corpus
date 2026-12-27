# PR ship receipt: AsyncTile-NRZ

- PR: https://github.com/Foundation-0/silic0n/pull/18 (Foundation-0/silic0n#18)
- Branch: feat/asynctile-nrz, commit 98455cc3c109d22954c895ed764adca3fea77f30
- Staged path: studies/asynctile-nrz/ (repo convention per #16/#17), 30 files = 29 payload + SHA256SUMS
- Integrity: sha256sum -c SHA256SUMS 29/29 OK, exit 0, both in deliverable/ and in the staged repo tree
- Hygiene: zero __pycache__, zero stray binaries, zero /home/ paths in any deliverable file
- Deliverable docs gate: FINDINGS.md, ENERGY.md, METHODS.md each PASS 0/0 (--dupes --strict)
- PR body pre-post gate: /tmp/asynctile_pr_body.md PASS 0 failure(s), 0 warning(s)
- PR body live read-back gate: /tmp/asynctile_pr_live.md PASS 0 failure(s), 0 warning(s), exit 0
- Live body matches local draft except one trailing newline added by GitHub
- Commit carries no AI trailers and no /home/ paths

# Ship receipt: PR #50 to Foundation-0/physics0 (PV / 6D KK de Sitter exact audit)

- PR: https://github.com/Foundation-0/physics0/pull/50 (#50), base `main`, state open
- Branch: `feat/polarizable-vacuum-kk-de-sitter-exact-audit`
- Commit SHA: b3ee18e209cc0a7f8a436952ce1269d82e3f8725
- Folder: `studies/polarizable_vacuum_kk_de_sitter_exact_audit/`, exactly 9 files added
- `sha256sum -c SHA256SUMS.txt`: 8/8 OK (source and clone)
- Live `--check` in clone: exit 0, 0 B stderr, PYCACHE=0
- Live stdout SHA-256: d4936c5a9f439e97736a27ee8fe84baa6ef3cb34a5a19db8851d4d265b58b5b6
- Leak scan on 9 files: 0 hits (/home/ paths, internal IDs, model/vendor names)
- apros gate `--dupes --strict`: staged body 0 failures, 0 warnings; live body 0 failures, 0 warnings
- Live body fetched back and diffed against staged: identical except trailing newline added by GitHub
- /dev/shm scratch deleted: clone, staged body, live body, check logs, path file (confirmed none remaining)
- Source bundle untouched: still 9 files, PYCACHE=0, 8/8 SHA OK

# Corpus build-artifact fix and push receipt

- Commit: `4cceb2d99ac4c3aff6e170129105b0beee1b37a3`.
- [PR #6](https://github.com/Foundation-0/aletheia-corpus/pull/6): OPEN; GitHub head confirmed at this commit; push exit 0.
- Corpus: 91,866 files, 12,157,670,391 uncompressed bytes; 1,762 paths changed.
- Outgoing pack measured 132,184,492 bytes (about 126 MiB).
- Excluded `.build`, `obj`, `generated`, `CMakeFiles`; tracked corpus artifact paths: 0.
- Original `door2_zeta_record/.build` remains present.
- Compiler self-test: PASS; no bare asserts added.
- R4 verify: `-I -B`, `-I -O -B`, `-I -B -W error`: 3/3 exit 0.
- `sha256sum -c --status SHA256SUMS`: exit 0.
- Scrub receipt: 0 live secrets remaining; private-key blocks are included in the secret checks (no separate remaining-key count reported).
- Mechanical sync dry-run with `--skip-corpus`: 3/3 modes exit 0.
- GPU runs 0; Lake builds 0; Claude calls 0.

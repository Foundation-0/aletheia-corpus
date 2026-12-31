# Witt carry verification receipt

- Inventory contains 8 hashed entries and 9 files including the manifest.

- R4 stdout SHA256 in all three Python modes is `2a5b6011fac740cb0ef4258813448c7a943aaa5f787b79a2b35d3cf38c3dabfd`.

- The three modes exited successfully with byte-identical stdout and empty stderr.

- The primary verifier killed 36/36 mutations. The independent checker killed 36/36.

- `crash_as_kill=0`. All 12 injected exceptions were classified as crashes.

- The apros strict gate reported 0 failures and 0 warnings.

- The read-only copy passed with file mode `0444` and directory mode `0555`. The copy was removed.

- Absolute and relative roots passed. File hashes and modification times matched before and after each check.

- `sha256sum -c` verified every manifest entry. `PYCACHE=0`.

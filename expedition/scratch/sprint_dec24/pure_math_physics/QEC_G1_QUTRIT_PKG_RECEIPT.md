# G1 tensor compression verification receipt

- Inventory has 9 SHA-256 entries and 10 files including the manifest. All entries passed checksum verification.
- Seal creation and all three Python check modes passed with empty stderr. Check stdout was byte-identical across modes.

- Bundle stdout SHA-256 `7407eb9f0e07ec10073910c8e670a1a825303848a32dd828a5484595055a80fd`.
- Primary stdout SHA-256 `e7ff9317c68ff39508fb6f5883a71a67b1c6e347b3751c6d5eccdf4b33646095`.

- Oracle stdout SHA-256 `dc89ae241b356894de39f35478c31e588f7893c4f4e7069b7325bb0a36b832a1`.
- Mutation suite stdout SHA-256 `2913a27ec1149b81c58dc21e7a8a2842f3cc6b64515fe0a10c09107bd4f3e12e`.

- Source logic kills were 34/34 for the primary and 34/34 for the oracle.
- Certificate tamper refusals totalled 59 (35 primary and 24 oracle). Bundle refusals totalled 30 in check mode and 30 in write mode.

- All 12 injected exceptions were classified as crashes. `crash_as_kill=0`.
- apros 0/0 on the README and manuscript.

- The 0444/0555 copy passed with a relative root. The absolute root passed. File modes, mtimes and hashes stayed identical in both checked trees.
- `PYCACHE=0`.

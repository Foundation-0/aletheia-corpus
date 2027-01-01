# Ship receipt: comparator hitting, projection, Ramsey

- PR: https://github.com/Foundation-0/math0/pull/600
- Branch: studies/comparator-wave3-hitting-projection-ramsey
- Commit: aef04b9bd3c18a841d33c22a571564f96d07958a
- Files: 9 (8 deliverables + SHA256SUMS.txt)
- Verifiers: both RC=0 under -I -B, -I -O -B, -I -B -W error; byte-identical stdout; 0 B stderr; PYCACHE=0
- Primary stdout: 614 B, SHA-256 f675ba5fff0f396b7998ec67cdeb9eef96f4aad6923595dd361f53147ea81b4e
- Independent stdout: 430 B, SHA-256 50dff38151edcb052988f319f493e3c301bf9c78985ff24461e719a0231530b5
- sha256sum -c: 8/8 OK
- apros gate (--dupes --strict): 0 failures, 0 warnings on all 5 .md files + PR body (local and live)
- Scrubbed: 0 em dashes, 0 en dashes, 0 /home/ paths, 0 internal IDs, 0 vendor names
- Verifier patch: external-refs check skips gracefully when refs/ absent; all finite math checks retained
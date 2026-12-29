# D1 Fix Receipt: LFM3-1.7B-SphereMap-LUT4-Deconv-v2/README.md
Scope: D1 only; staged README.md edited and SHA256SUMS refreshed, nothing else.
Caveat added: GS1/GS2/GS_block start at A with a uniform ridge penalty; M2 starts from pass-1 scales under a ridge grid; order effect not isolated.
PPL added: A 39.8400 / 22.3622 / 6.0615 / 12.6814 (Wiki 2K / Wiki 16K / GSM8K / ARC-C) alongside v1 and v2 (M2), honest v2-vs-v1 trade-off kept.
Pre README SHA-256: 1465a40689bba91856b679c1c634a2b4999eba431439f4b25bfbf6d9ee46cae5
Post README SHA-256: f808c7fef68833406d20c22a985c2583ee238bf2d35081f211e627d10dc0ee49
14/14 non-README staged payload files byte-identical pre/post (incl. model.safetensors, measurements.json, lut4.py, LICENSE, NOTICE).
deliverable/ completely untouched: 72/72 files byte-identical pre/post (frozen PROTOCOL.md and results/freeze.sha256 intact).
apros (--dupes --strict): PASS, 0 failure(s), 0 warning(s), RC=0.
0 leaks: 0 host paths (/home/, shahid), 0 internal IDs, 0 em dashes.
0 broken links: 3/3 relative links resolve (LICENSE, measurements.json, verification.json).
SHA256SUMS: 15/15 OK, 0 strays, sorted, excludes itself.
New SHA256SUMS SHA-256: 1881c5d6f8e3f6f647611d08fc20b7c9461535df1115f8b10739b7bffcc56fe8

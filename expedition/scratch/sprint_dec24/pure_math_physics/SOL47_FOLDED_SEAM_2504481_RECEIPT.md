# Folded-seam study verification receipt

| Check | Result |
|---|---|
| Acceptance gates | All gates passed. Prose 0 failures and 0 warnings, leak matches 0, manifest 8/8, study files 9, bytecode files 0. |
| Four bundle modes | All four replays exited 0 with 0 B stderr. Their shared stdout SHA-256 is `133dbe1a5d65fb5b3ac3e7811703db36987bf57ce7f0db604c348fd45c714c0e`. |
| Child output hashes | Child stdout SHA-256 primary `4bc73c9d870c34e446a574b02d29689fafd262b148d39a5c15cbb516ad7846d3`, oracle `ac6d98eb584562bf007ff0582330913083a1d9b8302a7a0afb7d2774e2d953a8`, mutation `cea12eab6e684b7ac29167612c41d0871b8b4777a07df2db7e4f1527897f288b`. |
| Source hashes | Source SHA-256 verifier `45fb561fea2fa4f5dece406c5b96693ec51b3bd5f5f4af4a7949326e4e4dbf08`, derivation `c15949cade86b465513a028e4988ad4c049399d8970fc4c6ea1d7a335acd34a1`, audit `0851db561fade56ec00fd477b96cdecad80484b5d9cc751601235438e297ff66`, original three-mode stdout `3a599e1064b0b4f25e5611caeef0c1b94af6c18ac1a11349102d682b208bb124`. |
| Mutation and reaper | 18 distinct edits, 36 paired baselines, 36 mathematical rejections, 0 crash kills. The wrong scorer counted 36 deliberate crashes. Reaper removed all 3 processes. |
| P1-1 | Lemma 6, nine strip rows in the primary and exact switch equality on the oracle polygons |
| P2-1, P2-2, P2-3 | Defined three-term scope and benchmark, 1,168 cells and 28 polygons with exact exponent, four accepted five-coordinate traces with inherited memory |
| P2-4, P2-5, P2-6, P2-7 | Width and state bounds plus three bases, terminal defect and four boundary rejections, strict prose and leak gates, nine canonical filenames |
| `BUNDLE_RECEIPT.json` | `028036467ef774f592834aa29beba3e550706ab3e79cb13556e9a277eaf2c702`, `CERTIFICATES.json` `7e046522c66aed1a51121b9db13530168973b58f20354b24e9519034aaadb1c2` |
| `MANUSCRIPT.md` | `713ae1065b82e9096b49b4b57aa2b83d0ad4260312cf9880e4ef3677d8aacfe9`, `README.md` `cc29158c8077e7252f3ceaf11a30e39c707cc207e774813140e04ed63aaf6f42` |
| `independent_oracle.py` | `d1395055a7b6a9958249f5557fedaa309126cfc4ee90ca8018a9b6dd08bcaf89`, `mutate_folded_seam.py` `09328e2122a52e93c244c4a8f455b00b8784c6345d61e7eab2451668614b2266` |
| `verify_bundle.py` | `e41360ba84474e7f24c820858c6c92692e27dc4a8fabdccc0eb5b34fe4135540`, `verify_folded_seam.py` `3899f68f0ed51cabcbb0afccfd59c19f89b346bd814a2c95ae987a20d0e0e557` |
| `SHA256SUMS.txt` | `4774ec2b3353cc8790675b558050ca431b34d3306312a17483a2ba003963cf8e` |

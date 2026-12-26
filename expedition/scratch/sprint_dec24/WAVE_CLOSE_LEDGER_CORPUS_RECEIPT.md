# Wave close · 2026-12-26 · LPI-355..LPI-361c

| PR | Exact commit | Lean and verifier counts | Fresh kernel at T0 |
| --- | --- | --- | --- |
| [math0#343](https://github.com/Foundation-0/math0/pull/343) | `cca923908ad5ec732bb9d7e1f62cb3abb92819d9` | 186 named proofs, 698,006 exact verifier calls | EXIT 0 |
| [continuum#97](https://github.com/Foundation-0/continuum/pull/97) | `9c49071a45099b239d50fdbb11b567b3aa2c7449` | 54 theorems, 1 ring instance, 18,206 scratch exact divisions, 15/15 stage faults caught | EXIT 0 (46 s) |
| [math0#344](https://github.com/Foundation-0/math0/pull/344) | `cf68bfdbe2f70d5459946f6a1c86c045319edb20` | 156 theorems, 19,287 exact checks | Integrated replay in progress |
| [definition#19](https://github.com/[REDACTED_SECRET:private_org_ref]/pull/19) | `b41ba7281098793608afe41b054926e31f513470` | 77 theorems, 95 exact checks, zero `Classical.choice` | EXIT 0 (21.11 s) |
| [continuum#98](https://github.com/Foundation-0/continuum/pull/98) | `d3ab933ea41d8ed955f08aaa71c23c37b8cc42b2` | 70 theorems + 20 definitions, 4,096 finite morphology cases, `apros` 0/0 | EXIT 0 |

- `math0#343` receipt SHA-256 `a9496bc4b8e0207f4d78a3b62aa1faa878c4aa75edef22c533ed80bcefa60c26`.
- `continuum#97` scratch and stage receipt SHA-256s `20147a5d954e747002842f9eca15964dddd0cb38105c35210c9ec963b4664788`, `16ff845e7c42a5c464ecd57007f75e6b0e35e79703481dc0d465358d0becaef2`.
- `math0#344` `LPI-358/358b/360` receipt SHA-256s `74f6498e9edb0dc8a4d4d5744c3ef9377d70949c99e65afab0442ef021e6c3c3`, `b331a4a16f8d9d9a38b44a75bbe959c6ec8116fd6aee99d7ce21f2a782b23aa6`, `7599be0d10ecffacd8f3661cf9ee856925080691a23450c09e093597e53184b7`.
- `definition#19` scratch and stage receipt SHA-256s `01b4e659784fc89efe12f0c309d8998184ec3df4ecc4f693d4ffeb9205ba9c60`, `2e8ecd1920453959d06258a0eca0dd7f6ee2e2aafb67719eeb63a6bbd3a8a2f0`.
- `continuum#98` receipt and PR body SHA-256s `71361b109df4c74d05dc3300b608355fb3c184b4128d887acba9d3eff0eb75f1`, `8dadf7f5b2591139f78b941097da3c9874ec91247bedf4b96e2a95a74187c1ca`.
- JSONL 372 valid records, unique `LPI-359` and `LPI-360`. Three math rows archived for three Stage 1 transfers, with `LPI-361b/c` sharing a row. WIP `25/25`.
- `epistemic_health_check` RC 0, `HEALTHY`, alerts 0, `K-07/K-08/K-09` PASS. Existing `K-11` warning covers P801–P807.
- `crystal_formula_check` RC 0. Slot 1 bytewise SHA-256 `fcdc4b0554105e9f286d87774a34bf8add2428770e78a92c202dae2ae41095c9`.
- SOP-8 `--include-torus` OK. Both coverage-gate mirror files match their sources, 15/15 tests passed.
- `--verify-only` 3/3 RC 0 and byte-identical stdout SHA-256 `15f544352bd8f1f304fb5102b1e193315149d96bfceadb3b0379d5061900cc74`. `sha256sum -c` 90,144/90,144 OK. Scrub receipt records 0 live secrets.
- `SHA256SUMS` SHA-256 `8afd0068981a3a60483cbe78f777a5bb50f90c8ccaf405c2d25a9e3d144c8d22`. `SECRET_SCRUB_RECEIPT.json` SHA-256 `8f940b524f72afe73fccbbba25982a75712ee18853a6bf41eefe15621811024c`.
- `aletheia-corpus` DCO commit `2780b9d293604f6190ca60ba945a67a86c3ebb91` on `corpus/sync-2026-12-24-clean`. Clean tree, one local commit ahead of upstream.

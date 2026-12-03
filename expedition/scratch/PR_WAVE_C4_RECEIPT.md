# Wave C4 `SOP-14` Promotion & `Foundation-0/ground0` Registration Receipt (`NimbusSheaf`)

- **Author Role:** `@ship-wave-c4` (`profiles/shipper.md`, strictly CPU-only, `0` GPU/weights)
- **Timestamp (UTC):** `2026-12-03T00:03:20Z`
- **Source Audit Receipt:**
  - `S264` (`NimbusSheaf`, `435` public declarations, `300` theorems): `verification/reports/AUDIT_S264_NIMBUS_SHEAF_R2.md` (`vibe / mistral-large-4-0` R2 **`PASS` — `0 P0 | 0 P1 | 0 P2` — zero defects!** `7/7` R1 findings verified closed; `435/435` public decls, `742/742` full-env `Lean.collectAxioms`, `18/18` live kernel-pinned milestone signatures, `4/4` R5 scientific + `27/27` adversarial tamper controls = `31/31` PASS, `3x -I` bit-identical).
- **Clean-Export Standalone Verification (Staged Public Copy ONLY — `0` Edits in `expedition/`):**
  - Exported all `12/12` core files (`LICENSE`, `README.md`, `verify_nimbus_sheaf.py`, and all `9/9` `lean/*` files) **100% byte-identical** from sealed `track-s264-nimbus-sheaf-lean/` to `Foundation-0/continuum#39` `packages/nimbus-sheaf-lean/`.
  - Regenerated standalone `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` via `python3 -I -B verify_nimbus_sheaf.py --standalone --generate` (`anchor_mode="standalone"`, `track=null`, `overall_pass=true`, `payload_sha256="e673207099baf200eac699063f416e8e7d531a9b5ebed818579cf5e629552eef"`), verified strict Law-4/Law-5 finite algebraic scope disclosure on `StepanovWeilToy`, clean-room Apache-2.0 provenance with zero copied non-commercial PDF content, and `0` internal workspace IDs across all `14` files.
- **Prior-Art `N0 -> N1` Receipt:** `scratch/N1_PRIOR_ART_WAVE_C4.md` (`sha256:d484f189763eaea09bdcb05c7c25afc06c048de6b62b2dca2ea78a548ed01935`, `audit-check --safety-scan --include-host-hygiene` PASS, `0/13` sibling continuum collisions).
- **Sealed Track Immutability (`0` Edits Verified Pre- and Post-Ship):**
  - `track-s264-nimbus-sheaf-lean/` (`14` files): `tree_sha256 = 35658c3fcab7acb3ec55717fdec93120f621fd7746920ac7baa8ac3120a25506` (**MATCH** pre- and post-ship).
  - Parent sealed anchors (**MATCH**): `BRIEF_nimbus_sheaf_lean.md` (`3e572457ca3a90155e35120fd06bb3b7ffe52d78d9877ea9461e840269d490b6`), `PORTALS_364_366_RH_FORMAL_0212.md` (`a2d762ef549fc54f110b2b341964a227887ac97e46d86be853c90affd3b1955d`), `PORTALS_367_372_HILBNET_TECH.md` (`14522d978aa36ed317c0f5e111d099f19affff0ff9e2ce5f0376c3574446bf44`).

---

## 1. Public Repository Pre-Flight & CodeQL Default-Setup Guard

| Repository | `isPrivate` | Default Branch | Repo License | `code-scanning/default-setup` | Action Taken |
|---|:---:|:---:|:---:|:---:|---|
| `Foundation-0/continuum` | `false` | `main` (`d02c95b9`) | Per-package (`Apache-2.0` / `MIT`) | `configured` | Omitted duplicate `codeql.yml`; added path-filtered `.github/workflows/verify-wave-c4-nimbus-sheaf-lean.yml` |
| `Foundation-0/ground0` | `false` | `main` | `Apache-2.0` | `configured` | Omitted duplicate `codeql.yml`; stacked cleanly on `ground0#9` (`c2981ea1`) |

---

## 2. Shipped Public Updates, Anchored Commits & Live CI Status

| Target Repo | PR / Update URL | Branch / Ref | Base | Head Commit SHA (40-char) | CI Status (Live Verified) |
|---|---|---|---|---|---|
| `Foundation-0/continuum` | https://github.com/Foundation-0/continuum/pull/39 | `feat/wave-c4-nimbus-sheaf-lean` | `main` (`d02c95b9`) | `63d879bc9f5f831979c5395be2a6a6c1e9ffd991` (`2026-12-02T23:56:51Z`) | **27/27 PASS** (`Verify NimbusSheaf (Pure-Init Lean 4.36.0)` 53s run `46999243424` + 4/4 CodeQL `46999239185` + `Pages/build`; `OPEN`, `MERGEABLE`, `CLEAN`) |
| `Foundation-0/ground0` | https://github.com/Foundation-0/ground0/pull/10 | `register/wave-c4-nimbus-sheaf-lean` | `main` (stacked cleanly on `ground0#9` `c2981ea1`) | `a0516f157f3dbdab6c69091404ec75e4d9067750` | **4/4 PASS** (`verify/verify` 7s run `46999825578` + 3/3 CodeQL `46999820148`; `OPEN`, `MERGEABLE`, `CLEAN`; **`91` entries, `5,501` Pure-`Init` Lean `4.36.0` decls!**) |

---

## 3. Live Pure-`Init` Lean `4.36.0` & 4-Layer Preservation Matrix (`+435` Decls -> `5,501` Total!)

| Ground0 Slug / Topic | Package Path & Library | Live Audited Decls (Theorems) | Observed Axioms (Breakdown) | Layer 2 Annotated Tag Ref & Tag SHA | Layer 3 Anchor Comment |
|---|---|---:|---|---|---|
| `nimbus-sheaf-lean` (`06-combinatorics-quotient-lp-and-formal-mathematics`) | `Foundation-0/continuum` `packages/nimbus-sheaf-lean` (`NimbusSheaf`, `Apache-2.0`) | **435** (`300`: `271 RatQ + 63 NimbusVietaCollapse + 60 CellularSheafNormality + 41 StepanovWeilToy`; `18/18` live kernel-pinned milestone signatures) | `61 []`, `6 [propext]`, `2 [Quot.sound]`, `366 [propext, Quot.sound]` (`742/742` full-env `Lean.collectAxioms`, `0` unaudited, `0` forbidden; `0` `Classical.choice`, `0` `sorryAx`) | `refs/tags/preserve/ground0/nimbus-sheaf-lean` (`133a76c71d848ffabf217ec15524ba85fbd1cc5e`, `"type": "tag"`) | https://github.com/Foundation-0/continuum/commit/63d879bc9f5f831979c5395be2a6a6c1e9ffd991#commitcomment-212966018 (`preservation-critical` `#B60205` verified) |

---

## 4. Local Verification, Hygiene & Merge-Tree Gate Receipts

- **`packages/nimbus-sheaf-lean/` (`14` files, `12/12` core files byte-identical to sealed source + regenerated standalone `STAGE1_*`):**
  - `3x -I` `verify_nimbus_sheaf.py --standalone --check --test` (`-I -B`, `-I -O -B`, `-I -B -W error`): **EXACT PASS** (`stdout_sha256: f69642131d89b2d245d51d5ebec1e3d4e54dfe9ee524cda0206d25b49838b916`, `payload_sha256: e673207099baf200eac699063f416e8e7d531a9b5ebed818579cf5e629552eef`, `435/435` public decls, `300` theorems, `742/742` full-env constants, `18/18` live milestone pins, `4/4` R5 scientific controls, `27/27` negative/tamper controls = `31/31`).
  - `aletheia audit-check --lean-audit --strict-ancestors --safety-scan --include-host-hygiene --allow-project-import NimbusSheaf --scripts verify_nimbus_sheaf.py`: **`PASS`** (`14` files, `6` Lean, `1` py, `2` json, `r4=1/1`, `0` findings, `0` leaks, `0` `.lake`, `0` `__pycache__`).
  - Full-tree internal-ID / host-path / secret scan: **`0` internal ID leaks** (only generic exception code `PREREG_ANCHOR_MISSING` in verifier).
- **`Foundation-0/continuum` (`continuum#39`):** `npm test` `18/18 PASS`; `audit-check --safety-scan --include-host-hygiene` PASS on `.github/workflows/verify-wave-c4-nimbus-sheaf-lean.yml` and `README.md`; `git merge-tree --write-tree origin/main HEAD` clean (`0a470013`).
- **`Foundation-0/ground0` (`ground0#10`):** `3x -I` `scripts/verify_ground0.py` **EXACT PASS** (`checks_run: 8513`, `entries: 91`, `topics: 11`, `theorems_indexed: 5501`, `findings: 0`, `stdout_sha256: c96c42a43e01036512b9df882a8e81ef885e836477989d6aa6ce05f2795e78c5`); `sha256sum -c SHA256SUMS` **`29/29 OK`**; `audit-check --safety-scan --include-host-hygiene` PASS (`30` files, `0` findings); `git merge-tree` clean against both `origin/main` and `origin/register/wave-c3-polymer-lean` (`3ac17e30`).

---

## 5. Staged Package File SHA-256 Ledger (`continuum#39` `packages/nimbus-sheaf-lean/`)

- `LICENSE`: `b22b5f4a47e686b0a8cc77d5053854f5e8b53d0c303505df7afd07d845d27bc6` *(identical to sealed)*
- `README.md`: `a8246c1e8b0657361f8b5edcbcabb06404cb44e5fb7e5c307b06a177514bf37d` *(identical to sealed)*
- `STAGE1_REPORT.md`: `f0b9a9d57992f4125a8754922e075667cd35adf1298ed663397b6db49679d314` *(standalone generated)*
- `STAGE1_VERDICT.json`: `d7b8ba0f97ad11d6e9e20e9b2b908918eb6e678764e1233d54179d25020e72a9` *(standalone generated)*
- `verify_nimbus_sheaf.py`: `2440ca8b061c74f3256e7f7f464ff950b43d4e53c3c52ab6ea6193dd98f48a7f` *(identical to sealed)*
- `lean/lean-toolchain`: `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` *(identical to sealed)*
- `lean/lakefile.toml`: `b5b8ca93230210aa1f557f0352b8afc6ca7091990a9f2f674a1c82dddf289b80` *(identical to sealed)*
- `lean/lake-manifest.json`: `42b0a909b392a8e35c449cbfd3f9f014805a0821dedf23d99604c946c5aac204` *(identical to sealed)*
- `lean/NimbusSheaf.lean`: `d3847374f2b77bd10e4359a86d4c1530e08405e72a0ed11ded5765fd7d26c529` *(identical to sealed)*
- `lean/VerifyAxioms.lean`: `88c8d07278e40000d9bb88de72c6562ae351ea7181e2d4686ebeb076dbb9883f` *(identical to sealed)*
- `lean/NimbusSheaf/RatQ.lean`: `e71bf0179b5183f2bd9e4c4fdc4857b4bba459dabcdc2ef1928f8c0fb12349c4` *(identical to sealed)*
- `lean/NimbusSheaf/NimbusVietaCollapse.lean`: `488fce826956e005bc13bc94a2d7c50cd9f85c74added701b90ed975cd95932f` *(identical to sealed)*
- `lean/NimbusSheaf/CellularSheafNormality.lean`: `1e34e919d1cd85f0978c3743cb01c3e1515365f807fc94ee2716b5eca42eee87` *(identical to sealed)*
- `lean/NimbusSheaf/StepanovWeilToy.lean`: `82e7b94b6a0b8e2df43851f3b480869398e4645770ca5788c034b53940a18aec` *(identical to sealed)*

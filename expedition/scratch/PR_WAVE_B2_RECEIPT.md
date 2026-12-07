# Wave B2 `SOP-14` Promotion & `Foundation-0/ground0` Registration Receipt (`LatticeIsotropy` + `SchurLatticeUpgrade`)

- **Author Role:** `@g0-wave-b2-shipper` (`profiles/shipper.md` + `profiles/engineer.md`, strictly CPU-only, 0 GPU/weights)
- **Timestamp (UTC):** `2026-12-02T17:51:00Z`
- **Source Audit Receipt:** `verification/reports/AUDIT_S244_S260A2_WAVE_B2_R2.md` (blinded `muse/muse-wonder-full-1.0` R2 `PASS | 0 P0 | 0 P1 | 4 minor P2`)
- **Prior-Art `N0 -> N1` Receipt:** `scratch/N1_PRIOR_ART_WAVE_B2.md` (`sha256:7f4d76239a8dc0447cc9e8eb3a45feae6afda17296fcb22c2ba6d8184a85f4bd`, `audit-check PASS`)
- **Sealed Track Immutability (`track-s244*` / `track-s260*`):** `0` edits to sealed tracks (`track-s260-trigcreal-unconditional-upgrade/SOURCE_ANCHOR_MANIFEST.json`: **`34/34` matched, `0` mismatches**); all **`27/27`** `.lean` files (`10` primary + `16` read-only `deps/` + `VerifyAxioms.lean`) are byte-identical between `scratch/stage_s244_s260a2/` and staged `packages/lattice-isotropy-upgrade/`:
  - `LatticeIsotropy.lean`: `586bf39cbf2ba4f21e41d58205bfd887f73b3340362ee6f9066befcf5cc2715f`
  - `LatticeIsotropy/ZPhi.lean`: `5ba4af824355290bd071a5c261ffdea426e1cf0d59a7b3bb03477c54c4db71f1`
  - `LatticeIsotropy/ChebyshevObstruction.lean`: `0a09743ccc07544b46f416177cae8dc5e67f843c8893bdcd835ac1495a2c4e64`
  - `LatticeIsotropy/V120Geometry.lean`: `5cc8096e75ab23acc20c8ea7fad0ec54fae8d39f49a3cd84d0b541775e05d908`
  - `LatticeIsotropy/FourDesignIsotropy.lean`: `d11f1400d653f77e9a8b2b8336127a0baa263d2f272a10ab071bce306035f508`
  - `LatticeIsotropy/V720Covering.lean`: `33377eb6fb596631072a451a9ced8c85ac5ee7037453a2ee10319df35f76a1e8`
  - `SchurLatticeUpgrade.lean`: `b167f7cf8a56ed0716a3b3396d0ee67baa0ae4e4d24db243954bf14ec0a0f90d`
  - `SchurLatticeUpgrade/CRealComplexCore.lean`: `a2337ac55de3c42d8542a5cf7bf69870b8f099addb93bcc82f47edfb05551584`
  - `SchurLatticeUpgrade/SchurUpgrade.lean`: `463b7f9c7853431ebecc78372188686552c0600f4075c8a516220abf26e5eacf`
  - `SchurLatticeUpgrade/LatticeUpgrade.lean`: `3c84acc77a5455d3575b75a25e8cca10f8f711a2cd1ac8d05cb8d47a0a254b2a`
  - `VerifyAxioms.lean`: `9687ab1845d416cfe7be2ce30f3ed9f5417aa84bb6874dcc85d75973d2fa0b8c`

---

## 1. Public Repository Pre-Flight & CodeQL Default-Setup Guard

| Repository | `isPrivate` | Default Branch | `code-scanning/default-setup` | Action Taken |
|---|:---:|:---:|:---:|---|
| `Foundation-0/continuum` | `false` | `main` | `configured` | Omitted duplicate `codeql.yml` |
| `Foundation-0/ground0` | `false` | `main` | `configured` | Omitted duplicate `codeql.yml` |

---

## 2. Opened Pull Requests & Anchored Commits (Zero Merges Into Default Branches)

| Target Repo | PR URL | Branch | Base | Head Commit SHA (40-char) | Scope |
|---|---|---|---|---|---|
| `Foundation-0/continuum` | https://github.com/Foundation-0/continuum/pull/35 | `feat/lattice-isotropy-creal-upgrade` | `main` (`d02c95b9`) | `ec784af154808d1e60025fa59396956e346e78ea` (`2026-12-02T17:45:52Z`) | `packages/lattice-isotropy-upgrade/` (`639` pure-`Init` Lean `4.36.0` decls = `449` `LatticeIsotropy` + `190` `SchurLatticeUpgrade`, `MIT`, `P2-1` README theorem subcounts fixed `49/57/47 = 153` + `VERIFICATION_RECEIPT.md:51` SHA synced in public PR copy only; `16` read-only `deps/` mirrors excluded from count) + root `README.md` (`MERGEABLE`) |
| `Foundation-0/ground0` | https://github.com/Foundation-0/ground0/pull/6 | `register/wave-b2-lattice-isotropy-upgrade` | `main` (stacked cleanly on `ground0#5` `df07a477`) | `8465d98bf8484d783574c794bae4cf01b020acdc` | `+2` `N1` pending-merge entries (`84 -> 86` entries, `3,054 -> 3,693` pure-`Init` Lean `4.36.0` decls, `MERGEABLE`) |

---

## 3. Live Pure-`Init` Lean `4.36.0` & 4-Layer Preservation Matrix (`+639` Decls)

| Ground0 Slug / Topic | Package Path & Library | Live Audited Decls (Theorems) | Observed Axioms (Breakdown) | Layer 2 Annotated Tag Ref & Tag SHA | Layer 3 Anchor Comment |
|---|---|---:|---|---|---|
| `lattice-isotropy-v120-four-design` (`01-pi-base-polytopes-and-lattices`) | `Foundation-0/continuum` `packages/lattice-isotropy-upgrade` (`LatticeIsotropy`, `MIT`) | **449** (`259`: `132 ZPhi + 27 ChebyshevObstruction + 16 V120Geometry + 51 FourDesignIsotropy + 33 V720Covering`) | `247 []`, `40 [propext]`, `1 [Quot.sound]`, `161 [propext, Quot.sound]` (`0` `Classical.choice`, `0` `sorryAx`) | `refs/tags/preserve/ground0/lattice-isotropy-v120-four-design` (`05bc32aa5ae81c66609ab6130430187e18907567`) | https://github.com/Foundation-0/continuum/commit/ec784af154808d1e60025fa59396956e346e78ea#commitcomment-212907469 |
| `schur-lattice-creal-upgrade` (`03-steklov-schur-and-spectral-galois-descent`) | `Foundation-0/continuum` `packages/lattice-isotropy-upgrade` (`SchurLatticeUpgrade`, `MIT`) | **190** (`153`: `49 CRealComplexCore + 57 SchurUpgrade + 47 LatticeUpgrade`) | `1 [propext]`, `189 [propext, Quot.sound]` (`0` `Classical.choice`, `0` `sorryAx`) | `refs/tags/preserve/ground0/schur-lattice-creal-upgrade` (`908597687251f9f300343ee1b4c41f33ceb41612`) | https://github.com/Foundation-0/continuum/commit/ec784af154808d1e60025fa59396956e346e78ea#commitcomment-212907469 |
| **Combined Wave B2** | `packages/lattice-isotropy-upgrade/` | **639** (`412` theorems + `227` defs/types) | `247 []`, `41 [propext]`, `1 [Quot.sound]`, `350 [propext, Quot.sound]` | Both live `"type": "tag"` objects verified via GitHub API | `preservation-critical` label verified on `Foundation-0/continuum` |

---

## 4. Public Staging Nit Closure (`P2-1` Only; `0` `.lean` / Sealed Track Edits)

- **`P2-1` (`packages/lattice-isotropy-upgrade/README.md:19-21`):** Updated `SchurLatticeUpgrade` per-file theorem subcounts from `64 (45)`, `70 (62)`, `56 (46)` to exact verified counts `64 (49)`, `70 (57)`, `56 (47)` (sum `153`, matching `VerifyAxioms.lean` and live Lean export), and atomically updated `VERIFICATION_RECEIPT.md:51` (`README.md` SHA-256 -> `b1027b0d9157740298d1de2121b591e63799f76da29aeb51f777097a5cdb2709`, `35/35` manifest rows matched with `0` mismatches).

---

## 5. Verification, Hygiene & Merge-Tree Gate Receipts

- **Live Isolated Lean `4.36.0` Build & `VerifyAxioms.lean` Sweep:** `PASS` (`55/55` jobs, `0` errors, `0` warnings, `639/639` exact 1-to-1 declaration bijection, `16/16` `deps/` mirrors SHA-pinned and excluded from count, `0` `Classical.choice`, `0` `sorryAx`, `"packages": []`, `0` `.lake/` left on disk).
- **`verify_lattice_isotropy.py --check --test` (`3x -I`):** Byte-identical `PASS` across `-I -B`, `-I -O -B`, `-I -B -W error` (`stdout_sha256: 2bfa2cd0be128235dd7774294b62ef39e14020017377fc4e24ebec07ffdf1d6a`, `19,625` AST nodes with `0` floats / `0` `/` / `0` bare asserts, `14/14` deep negative controls rejected, `5/5` test groups passed).
- **Standalone `pytest` (`test_lattice_isotropy.py`):** **`5 passed in 15.86s`** (`0` warnings, `0` `__pycache__`).
- **`Foundation-0/continuum` `npm test`:** **`18 / 18 PASS`**.
- **`aletheia audit-check --safety-scan --include-host-hygiene [--strict-ancestors --lean-audit ...]`:** `PASS` (`0` findings, `0` leaks, `0` CRLF, `0` `.lake`, `0` `__pycache__`, `0` binaries) across `packages/lattice-isotropy-upgrade` (`36` files, `27` `.lean`, `--scripts test_lattice_isotropy.py` R4 `1/1`), continuum `README.md`, `publish/ground0-wave-b2` (`30` files), and `scratch/N1_PRIOR_ART_WAVE_B2.md`. Exhaustive forbidden-ID scan across all `37` staged continuum files returned `0` hits.
- **`Foundation-0/ground0` Full Validator Suite (`ground0#6`):**
  - `python3 -I -B scripts/verify_ground0.py`, `-I -O -B`, `-I -B -W error`: **byte-identical `VERDICT: PASS`** (`checks_run: 7901`, `entries: 86`, `topics: 11`, `theorems_indexed: 3693`, `findings: 0`, `stdout_sha256: 3bb911e0a910980b6a44c4bc9cc79ff3c5429b39d9f92e9fca27465bd0f766d2`).
  - `sha256sum -c SHA256SUMS`: **`29 / 29 OK`**.
  - Key-file existence verified: `16/16` (`lattice-isotropy-v120-four-design`) + `14/14` (`schur-lattice-creal-upgrade`) present on `continuum#35` HEAD.
- **Merge-Tree Checks:**
  - `continuum#35` (`ec784af1`): clean merge into `main` (`d02c95b9`); zero file overlap under `packages/` with open `continuum#33` (`0994c4c7`) and `continuum#34` (`82c1ffa8`) (expected 1-line adjacent insertion on root `README.md`).
  - `ground0#6` (`8465d98b`): clean merge into both `main` (`25a55525`) and `ground0#5` (`df07a477`); expected ledger-file overlap with open `ground0#3` (`93f271c6`) if `#3` merges first.
- **GitHub Actions Status (Observed at PR Creation):** Both PRs verified `OPEN` & `MERGEABLE`; GitHub Actions / CodeQL check-runs queued asynchronously after PR creation (`total_count: 0` at `17:50:15Z`, matching Wave B1's ~2–15 min runner dispatch window; no duplicate `codeql.yml` added).

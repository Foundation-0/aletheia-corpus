# Wave C5 `SOP-14` Promotion & `Foundation-0/ground0` Registration Receipt (`ISPPureInit`)

- **Author Role:** `@ship-wave-c5` (`profiles/shipper.md`, strictly CPU-only, `0` GPU/weights)
- **Timestamp (UTC):** `2026-12-03T00:48:00Z`
- **Source Audit Receipt:**
  - `S265` (`ISPPureInit`, `542` public declarations, `376` theorems): `verification/reports/AUDIT_S265_ISP_PURE_INIT_R2.md` (`muse / muse-wonder-full-1.0` R2 **`0 P0 | 0 P1 | 1 cosmetic P2`** — `7/7` R1 findings verified closed; `542/542` public decls, `906/906` full-env `Lean.collectAxioms` via `env.constants.fold`, `31/31` live kernel-pinned milestone signatures, `4/4` R5 scientific + `27/27` adversarial tamper controls = `31/31` PASS, `3x -I` bit-identical; sole R2 `P2-1` was a stale comment/docstring `26 negative = 30 total` at `verify_isp_pure_init.py:2644,2673`).
- **Clean-Export Standalone Verification (Staged Public Copy ONLY — `0` Edits in `expedition/`):**
  - Exported all `11/11` core Lean/doc/license files (`LICENSE`, `README.md`, and all `9/9` `lean/*` files) **100% byte-identical** from sealed `track-s265-isp-pure-init/` to `Foundation-0/continuum#40` `packages/isp-pure-init/`.
  - On the staged public copy of `verify_isp_pure_init.py` ONLY, closed R2 `P2-1` (`26 negative = 30` -> `27 negative = 31` at `:2644,2673`) and generalized internal-ID self-test/detector literals (`:2293-2296,3022`) to eliminate all internal workspace fragments while keeping the leak scanner strictly broader.
  - Regenerated standalone `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` via `python3 -I -B verify_isp_pure_init.py --standalone --generate` (`anchor_mode="standalone"`, `overall_pass=true`, `payload_sha256="f903a98a5a16d3b4bb408e18b404e586815ff774074cdc78b4ea326128b00321"`), verified strict Law-4/Law-5 finite-dimensional & `c_00(Q)` scope disclosure (zero $\ell^2$ completeness claim), clean-room Apache-2.0 provenance, and `0` internal workspace IDs across all `14` files.
- **Prior-Art `N0 -> N1` Receipt:** `scratch/N1_PRIOR_ART_WAVE_C5.md` (`sha256:0f083d62d87aba2247135d2101cf2d6fabe74fa9683a01eb973fde335eb0f468`, `audit-check --safety-scan --include-host-hygiene` PASS, `0/14` sibling continuum collisions, first-party GitHub API contrast with `anthropics/formal-math/isp-hilbert-spaces` [Lean `v4.34.1` + Mathlib + `Classical.choice`]).
- **Sealed Track Immutability (`0` Edits Verified Pre- and Post-Ship):**
  - `track-s265-isp-pure-init/` (`14` files): `tree_sha256 = 1730db7e38235e3869b150849150a42edb008856e9df976b987fbd3df84a1543` (**MATCH** pre- and post-ship).
  - Parent sealed anchors (**MATCH**): `BRIEF_isp_pure_init.md` (`3a0ac6d62ee0cc9fedcf157884ee7cccbd08665d77b62b93642fc8324dffe5e3`), `PORTALS_364_366_RH_FORMAL_0212.md` (`a2d762ef549fc54f110b2b341964a227887ac97e46d86be853c90affd3b1955d`).

---

## 1. Public Repository Pre-Flight & CodeQL Default-Setup Guard

| Repository | `isPrivate` | Default Branch | Repo License | `code-scanning/default-setup` | Action Taken |
|---|:---:|:---:|:---:|:---:|---|
| `Foundation-0/continuum` | `false` | `main` (`d02c95b9`) | Per-package (`Apache-2.0` / `MIT`) | `configured` | Omitted duplicate `codeql.yml`; added path-filtered `.github/workflows/verify-wave-c5-isp-pure-init.yml` |
| `Foundation-0/ground0` | `false` | `main` | `Apache-2.0` | `configured` | Omitted duplicate `codeql.yml`; stacked cleanly on `ground0#10` (`a0516f15`) |

---

## 2. Shipped Public Updates, Anchored Commits & Live CI Status

| Target Repo | PR / Update URL | Branch / Ref | Base | Head Commit SHA (40-char) | CI Status (Live Verified) |
|---|---|---|---|---|---|
| `Foundation-0/continuum` | https://github.com/Foundation-0/continuum/pull/40 | `feat/wave-c5-isp-pure-init` | `main` (`d02c95b9`) | `774595ab27b5b74457477d387fa7394bbfe6c49f` (`2026-12-03T00:42:26Z`) | **27/27 PASS** (`Verify ISPPureInit (Pure-Init Lean 4.36.0)` 57s run `47005571472` + 4/4 CodeQL `47005566886` + `Pages/build` `47005571298`; `OPEN`, `MERGEABLE`, `CLEAN`) |
| `Foundation-0/ground0` | https://github.com/Foundation-0/ground0/pull/11 | `register/wave-c5-isp-pure-init` | `main` (stacked cleanly on `ground0#10` `a0516f15`) | `ef1eb9e68c7ff7ac454c9b662328a11d1239fc53` | **4/4 PASS** (`verify/verify` 6s run `47006006362` + 3/3 CodeQL `47006003548`; `OPEN`, `MERGEABLE`, `CLEAN`; **`92` entries, `6,043` Pure-`Init` Lean `4.36.0` decls — breaking `6,000`!**) |

---

## 3. Live Pure-`Init` Lean `4.36.0` & 4-Layer Preservation Matrix (`+542` Decls -> `6,043` Total!)

| Ground0 Slug / Topic | Package Path & Library | Live Audited Decls (Theorems) | Observed Axioms (Breakdown) | Layer 2 Annotated Tag Ref & Tag SHA | Layer 3 Anchor Comment |
|---|---|---:|---|---|---|
| `isp-pure-init` (`06-combinatorics-quotient-lp-and-formal-mathematics`) | `Foundation-0/continuum` `packages/isp-pure-init` (`ISPPureInit`, `Apache-2.0`) | **542** (`376`: `258 RatQ + 92 InvariantSubspaceLattice + 82 CyclicKrylovObstruction + 110 ShiftSequenceOperator`; `31/31` live kernel-pinned milestone signatures) | `58 []`, `11 [propext]`, `7 [Quot.sound]`, `466 [propext, Quot.sound]` (`906/906` full-env `Lean.collectAxioms`, `0` unaudited, `0` unexpected, `0` forbidden; `0` `Classical.choice`, `0` `sorryAx`) | `refs/tags/preserve/ground0/isp-pure-init` (`60fcfab4a95f925b954b7fca3f82e602a77302e5`, `"type": "tag"`) | https://github.com/Foundation-0/continuum/commit/774595ab27b5b74457477d387fa7394bbfe6c49f#commitcomment-212971317 (`preservation-critical` `#B60205` verified) |

---

## 4. Local Verification, Hygiene & Merge-Tree Gate Receipts

- **`packages/isp-pure-init/` (`14` files, `11/11` core Lean/doc/license files byte-identical to sealed source + staged `P2-1`/hygiene cleanup on `verify_isp_pure_init.py` + regenerated standalone `STAGE1_*`):**
  - `3x -I` `verify_isp_pure_init.py --standalone --check --test` (`-I -B`, `-I -O -B`, `-I -B -W error`): **EXACT PASS** (`stdout_sha256: d5ef1dbd7ad8ac9e6a8d54a4d42bf9b643d7a4f411f9b3db4eb4ee5d921428d9`, `payload_sha256: f903a98a5a16d3b4bb408e18b404e586815ff774074cdc78b4ea326128b00321`, `542/542` public decls, `376` theorems, `906/906` full-env constants, `31/31` live milestone pins, `4/4` R5 scientific controls, `27/27` negative/tamper controls = `31/31`).
  - `aletheia audit-check --scripts verify_isp_pure_init.py --lean-audit --allow-project-import ISPPureInit --strict-ancestors --safety-scan --include-host-hygiene`: **`PASS`** (`14` files, `6` Lean, `1` py, `2` json, `r4=1/1`, `0` findings, `0` leaks, `0` `.lake`, `0` `__pycache__`).
  - Full-tree internal-ID / host-path / secret scan: **`0` internal ID leaks** (`0` `s265`/`364_`/`g0-isp`/`SOP-`/host paths).
- **`Foundation-0/continuum` (`continuum#40`):** `npm test` `18/18 PASS`; `audit-check --safety-scan --include-host-hygiene` PASS on `.github/workflows/verify-wave-c5-isp-pure-init.yml` and `README.md`; `git merge-tree --write-tree origin/main HEAD` clean (`1bfc22ca`).
- **`Foundation-0/ground0` (`ground0#11`):** `3x -I` `scripts/verify_ground0.py` **EXACT PASS** (`checks_run: 8633`, `entries: 92`, `topics: 11`, `theorems_indexed: 6043`, `findings: 0`, `stdout_sha256: a54a47b84d58cee4a0fe981ae9e7b48c8a37b05c7f69bd269462bc31b9c8c807`); `sha256sum -c SHA256SUMS` **`29/29 OK`**; `audit-check --safety-scan --include-host-hygiene` PASS (`30` files, `0` findings); `git merge-tree` clean against both `origin/main` and `origin/register/wave-c4-nimbus-sheaf-lean` (`56bb0894`).

---

## 5. Staged Package File SHA-256 Ledger (`continuum#40` `packages/isp-pure-init/`)

- `LICENSE`: `3f7cd8c160d5302eb976f24e39d558864faeaebda1a788c895e6003d3d58be9c` *(identical to sealed)*
- `README.md`: `4db2fe29eae3d91063f03ba85b19fa56ef15db09380d5442a4e39cef95320caf` *(identical to sealed)*
- `STAGE1_REPORT.md`: `2a684d64649befd26176d388ed1613dba514cf750bdf8f4b0fe24158ad132bff` *(standalone generated)*
- `STAGE1_VERDICT.json`: `ea3ccadc9c09b23dd272907abe728196d04b163154bbc2f6d073117d3fcf34e1` *(standalone generated)*
- `verify_isp_pure_init.py`: `aef2bc8069ed61e557e866834a908c4910224ce2e3e34c11f5020491325bbe57` *(staged P2-1 count & leak-pattern generalization)*
- `lean/lean-toolchain`: `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` *(identical to sealed)*
- `lean/lakefile.toml`: `3fd5ab6c1a10047a70bac941438a7b618d0f3fc148e55f47ad18d9dd87c534a2` *(identical to sealed)*
- `lean/lake-manifest.json`: `b057ae09e2141c96dfb8db83207961b8881020bc327ea4838b9157f10903c963` *(identical to sealed)*
- `lean/ISPPureInit.lean`: `f917c7383e1ea84217c709490b005580595c26b9b6dfc28df7e82c0327ba145a` *(identical to sealed)*
- `lean/VerifyAxioms.lean`: `c96655f07b75685b215fee1611f2562b7467b8e4caf798c87a93f4674dfa3815` *(identical to sealed)*
- `lean/ISPPureInit/RatQ.lean`: `d2d6877047779c79530c7403ab5b52ee9b7a40566c646a9e974c1b56fe11822e` *(identical to sealed)*
- `lean/ISPPureInit/InvariantSubspaceLattice.lean`: `9ec85ebff2c5885508cdc5e9ff9c210ee33eb54c366cd992f9cea8d025241f78` *(identical to sealed)*
- `lean/ISPPureInit/CyclicKrylovObstruction.lean`: `b3c03b106749cebe82df10680d3849de201e9549c1fc008e67eb88f278022298` *(identical to sealed)*
- `lean/ISPPureInit/ShiftSequenceOperator.lean`: `cb14d917248b3a85d19f17771fef6131ffd2cee9676a8ea78c956e39a5becd45` *(identical to sealed)*

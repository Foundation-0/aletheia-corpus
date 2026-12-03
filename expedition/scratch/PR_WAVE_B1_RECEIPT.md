# Wave B1 `SOP-14` Promotion & `Foundation-0/ground0` Registration Receipt (`S250 ContinuumCore`)

- **Author Role:** `@g0-wave-b1-shipper` (`profiles/shipper.md` + `profiles/engineer.md`, strictly CPU-only, 0 GPU/weights)
- **Timestamp (UTC):** `2026-12-02T16:36:00Z`
- **Source Audit Receipt:** `verification/reports/AUDIT_S250_CONTINUUM_CORE_R2.md` (`PASS | 0 P0 | 0 P1 | 2 P2`)
- **Prior-Art `N0 -> N1` Receipt:** `scratch/N1_PRIOR_ART_WAVE_B1.md` (`sha256:07556c749cbed08bfe58057311ac870aa45d20c7c92e60fda89a3e499bddce0e`, `audit-check PASS`)
- **Sealed Track Immutability (`track-s250-continuum-core-option2/`):** `0` edits to sealed track; all `6/6` `.lean` anchors byte-identical between sealed track and staged public copy (`packages/continuum-core/core/`):
  - `core/ContinuumCore.lean`: `37f8a7debfd0400c535838728d3f92d32a1034c8e7086f8471a2838d18d932be`
  - `core/ContinuumCore/RatQ.lean`: `3f7b726235a34085acf7916bb00b2715b8a331c918228500d9eee1a4238b2143`
  - `core/ContinuumCore/ConstructiveReal.lean`: `5ed4f097230370a342fd4b3f5e6176bc692176436af7e556849e5c9729a8fce0`
  - `core/ContinuumCore/SinEnclosure.lean`: `a7b939b460aae9b0e70f2da211857143a2411c4caa3dea3c94258053648a078e`
  - `core/ContinuumCore/ContinuumBridge.lean`: `a872dd097de500836124d233452419512c8cac9a0efff75dea1c0e7c7c2036cc`
  - `core/VerifyAxioms.lean`: `2c647b35894df3292b5a2532742fc0f409a96e17bb3a1ef6d2f6ca11c2998195`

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
| `Foundation-0/continuum` | https://github.com/Foundation-0/continuum/pull/34 | `feat/continuum-core-lean` | `main` (`d02c95b9`) | `82c1ffa8065502ece915cbf0e17d1928134d576f` (`2026-12-02T16:29:27Z`) | `packages/continuum-core/` (`444` pure-`Init` Lean `4.36.0` decls, `Apache-2.0`, 2 cosmetic R2 P2 labels cleaned in public staging copy only) + root `README.md` |
| `Foundation-0/ground0` | https://github.com/Foundation-0/ground0/pull/5 | `register/wave-b1-continuum-core` | `main` (stacked cleanly on `ground0#4` `5bbe161c`) | `df07a477c5fc7e20cb74a34c4cc45432b83542b2` | `+1` `N1` pending-merge entry (`83 -> 84` entries, `2,610 -> 3,054` pure-`Init` Lean `4.36.0` decls) |

---

## 3. Live Pure-`Init` Lean `4.36.0` & 4-Layer Preservation Matrix (`+444` Decls)

| Ground0 Slug / Topic | Package Path & Library | Live Audited Decls | Observed Axioms (Breakdown) | Layer 2 Tag Ref & Tag SHA | Layer 3 Anchor Comment |
|---|---|---:|---|---|---|
| `continuum-core-constructive-limits` (`02-continuum-foundations-and-constructive-limits`) | `Foundation-0/continuum` `packages/continuum-core` (`ContinuumCore`, `Apache-2.0`) | **444** (`213 RatQ + 122 ConstructiveReal + 18 SinEnclosure + 91 ContinuumBridge`) | `40 []`, `18 [propext]`, `1 [Quot.sound]`, `385 [propext, Quot.sound]` (`0` `Classical.choice`, `0` `sorryAx`) | `refs/tags/preserve/ground0/continuum-core-constructive-limits` (`1eb30e0b82f1421f44d37c5a3de1aef4b657f42d`) | https://github.com/Foundation-0/continuum/commit/82c1ffa8065502ece915cbf0e17d1928134d576f#commitcomment-212893970 |

---

## 4. Cosmetic R2 P2 Staging Clean-Up (Public Copy Only; `0` `.lean` / Sealed Track Edits)

1. **`P2-1` (`_r5` label):** Renamed `core/test_continuum_core_r5.py` -> `core/test_continuum_core_gate.py` in `packages/continuum-core/` and updated references in `core/continuum_core_gate.py`, `core/verify_continuum_core.py`, and `CONTINUUM_CORE_RECEIPT.md`.
2. **`P2-2` (`Option-II` / `option2` label):** Updated schema `continuum_core.option2_oracle.v2` -> `continuum_core.oracle.v2` and dropped `Option-II` from `core/verify_continuum_core.py`, `analytic-bridge/{README.md,BRIDGE_SPEC.md,lakefile.toml.spec}`, and `CONTINUUM_CORE_RECEIPT.md`; added top-level `packages/continuum-core/README.md` and synced the 19-file SHA-256 manifest and live `stdout_sha256`.

---

## 5. Verification, Hygiene & Merge-Tree Gate Receipts

- **Live Isolated Lean `4.36.0` Build & `VerifyAxioms.lean` Sweep:** `PASS` (`12/12` jobs, `0` errors, `0` warnings, `444/444` exact declaration name-set match, `0` `Classical.choice`, `0` `sorryAx`, `"packages": []`, `0` `.lake/` left on disk).
- **`core/verify_continuum_core.py` (`3x -I`):** Byte-identical `PASS` across `-I -B`, `-I -O -B`, `-I -B -W error` (`stdout_sha256: fa11832abcd22cdfc97e435051a4490194f2603a6466ce151c574221eb17473b`, `14/14` deep negative controls).
- **`core/test_continuum_core_gate.py` (`3x -I`) + Uncapped Mutation (`aletheia mutate --max-mutants 0` on `core/continuum_core_gate.py`):** Byte-identical `PASS` (`stdout_sha256: f07763a03610ea6f66631ceac609fa80a2c9e32dca4f085d5b12fe486c030b98`); **`176 / 176` mutants killed (`100.0%`, `0` survivors)**.
- **`Foundation-0/continuum` `npm test`:** `18 / 18 PASS`; GitHub CI on `continuum#34` `25/25` workflow + CodeQL Analyze jobs green (`0` failing).
- **`aletheia audit-check --safety-scan --include-host-hygiene [--strict-ancestors --lean-audit --allow-project-import ContinuumCore]`:** `PASS` (`0` findings, `0` leaks, `0` CRLF, `0` `.lake`, `0` `__pycache__`, `0` binaries) across `packages/continuum-core` (`20` files, `6` `.lean`, `2/2` R4 scripts), continuum `README.md`, `publish/ground0-wave-b1` (`30` files), and `scratch/N1_PRIOR_ART_WAVE_B1.md`.
- **`Foundation-0/ground0` Full Validator Suite (`ground0#5`):**
  - `python3 -I -B scripts/verify_ground0.py`, `-I -O -B`, `-I -B -W error`: **byte-identical `VERDICT: PASS`** (`checks_run: 7655`, `entries: 84`, `topics: 11`, `theorems_indexed: 3054`, `findings: 0`, `stdout_sha256: fbdd411da4c27003f1afb7a8cc8de18edd52862606a7ba44d44b73b928986e53`).
  - `sha256sum -c SHA256SUMS`: **`29 / 29 OK`**.
- **Merge-Tree Checks:**
  - `continuum#34` (`82c1ffa8`): clean merge into `main` (`d02c95b9`); zero file overlap under `packages/` with open `continuum#33` (`0994c4c7`, expected 1-line adjacent insertion on root `README.md`).
  - `ground0#5` (`df07a477`): clean merge into both `main` (`25a55525`) and `ground0#4` (`5bbe161c`); expected ledger-file overlap with open `ground0#3` (`93f271c6`) if `#3` merges first.

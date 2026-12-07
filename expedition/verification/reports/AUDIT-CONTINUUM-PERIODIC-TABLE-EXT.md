# Cross-Architecture External Audit Report — `AUDIT-CONTINUUM-PERIODIC-TABLE-EXT` (`Foundation-0/continuum`, `feat/cross-civilizational-periodic-table-of-invariants @ dfa9c94c`)

- **Audit ID / Queue Item:** `AUDIT-CONTINUUM-PERIODIC-TABLE-EXT` (`#3651` / `#3652`)
- **Repository / Branch / Commit:** `Foundation-0/continuum` (`isPrivate == false` verified), branch `feat/cross-civilizational-periodic-table-of-invariants` at `dfa9c94c4585f91cf31977acb8c2bc64be18bbf1` (`+1` DCO-signed commit off `origin/main @ 1c9a9ef`, `5` purely additive files under `periodic-table-invariants/`, `+1400/-0`)
- **Timestamp (UTC):** `2026-11-26T11:16:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `vibe 3.1.4` (`--model mistral-large-4-0 --thinking medium`, resumed zero-tool session `2ea9c7f6-fcc1-177a-c5f1-ded39f683811`) -> **`NEEDS_FIX`** (`1` blocker, `5` advisories, `62/62` independent pure-$\mathbb{Q}/\mathbb{Z}$ from-scratch math repro PASS)
  2. `vibe 3.1.4` (`--model zai-glm-5-3-flash`) -> **`NEEDS_FIX`** (public safety/internal `AUDIT-*` tags, `SFU-free` jargon, self-hash validator bypasses, `schur_3x3_elim_last` shape guard)
  3. `opencode` (`--auto --archived --standalone -m opencode-go/gpt-6-luna`) -> **`NEEDS_FIX`** (`validate_*` self-hash witness bypasses, `cancellation_kappa_q` docstring clamp, `576/576` Sona / unexecuted table witness framing, `AUDIT-*` / `continuum.md` internal references)
  4. **Direct Router Verification:** Directly verified all 10 `PROVENANCE_DIGESTS` lengths (`primary_heritage_engines_cert` = **63 hex chars**!), `grep -n 'AUDIT-'`, missing `continuum.md` on `origin/main`, live forgery acceptance (`REPRO_CERT_FORGERY_ACCEPTED=True`, `REPRO_TABLE_FORGERY_ACCEPTED=True`), `IndexError` on `schur_3x3_elim_last([[1]])`, `75/75` `aletheia mutate`, `aletheia audit-check PASS`, `-I` parity, and `git merge-tree --write-tree RC=0` across all branches (`0` `__pycache__`, `DIRTY=0`).

---

## 1. Overall Verdict: **NEEDS_FIX** (`3` Cross-Family Blockers `B1`–`B3` + `4` Advisories `A1`–`A4`; Core Pure-$\mathbb{Q}/\mathbb{Z}$ Math Is `100%` Exact)

All **61 exact checks** (`A=9/9`, `B=8/8`, `C=9/9`, `D=7/7`, `opposing_pair=13/13`, `modular_flow=15/15`) and pure-$\mathbb{Q}/\mathbb{Z}$ AST invariants (`0` float literals, `0` `float()`, `0` `math.log*`, `0` bare `assert`, `0` stdout bytes in `-I` test suite, `75/75` `aletheia mutate`, `13/13` clean `merge-tree`) **PASS**. However, three independent frontier architectures uncovered **three concrete blockers** that should be amended before pushing the PR:

### Blocking Findings (`B1`–`B3`)

1. **`B1` — Malformed 63-Character SHA-256 Provenance Digest (`verify_periodic_table_invariants.py:68`, `periodic_table_of_invariants.json:90,198`):**
   - `PROVENANCE_DIGESTS["primary_heritage_engines_cert"]` is `"d0d2e98a6469ae6fff954cb8b8bfd7222a2d6a549ad17bdd59d669dfd8eeb7c"` — **`63` hexadecimal characters instead of `64`** (directly reproduced via `len(v) == 63`; all other `9` digests are `64` hex chars). A 63-hex string cannot be a valid SHA-256 digest of any constituent artifact and was only accepted because `validate_periodic_table` never enforces `len == 64` hex formatting or cross-checks constituent digests.
   - **Required Fix:** Replace with the verified `64`-hex SHA-256 digest of the `primary_heritage_engines_cert` artifact (and enforce strict `64`-char lowercase hex format in `validate_periodic_table`).

2. **`B2` — Internal Audit Tag Leaks, Missing Anchor File, & Internal GPU Jargon (`README.md:3,9,17,18,22,30`, `periodic_table_of_invariants.json:3,84,124,146,157`, `verify_periodic_table_invariants.py:5,9,22,28,34,220,381,459,523,611,642,664,675,710`):**
   - Public PR files expose unexplained internal synthesis tags **`AUDIT-002`, `AUDIT-004`, `AUDIT-008R`, `AUDIT-018`, `AUDIT-019`**, cite an unresolvable absent document **`continuum.md`** (`origin/main` contains only root `README.md`), and use undefined internal GPU/hardware jargon **`"SFU-free"`** inside `PT-08` `exact_witness` (`"SFU-free exact rational sphere and spinor transport map"`).
   - **Required Fix:** Remove all `AUDIT-*` identifiers across `README.md`, `periodic_table_of_invariants.json`, and `verify_periodic_table_invariants.py`; replace `"SFU-free"` on `PT-08` with concrete mathematical/computational wording (e.g., `"Exact rational stereographic Cayley sphere and spinor transport map"`); and drop or self-contain any `continuum.md` section dependency not present on `origin/main`.

3. **`B3` — Self-Hash Validator Acceptance of Forged Witnesses & Entry Mismatches (`verify_periodic_table_invariants.py:769-816`, `test_periodic_table_invariants.py:127-190`):**
   - `validate_certificate(cert)` checks only count fields and self-computable `canonical_sha256(cert)`, allowing arbitrary falsified witness fields (directly reproduced: setting `class_a_zu_beats_22_7_floor = 999999` + recomputed `result_sha256` passes `validate_certificate`).
   - `validate_periodic_table(table)` checks only `len(entries) == 16`, `family_count == 5`, `provenance_digests == PROVENANCE_DIGESTS`, and self-hash `canonical_sha256(table)`, allowing duplicated `entry_id`s, bogus `morphism_grade` values, mismatched entry `provenance_sha256` vs `PROVENANCE_DIGESTS[provenance_key]`, decoupled `families`, and forged `exact_witness` text once `result_sha256` is recomputed (directly reproduced as `REPRO_TABLE_FORGERY_ACCEPTED=True`).
   - **Required Fix:** Validate `64`-hex SHA-256 format, per-entry schema/uniqueness/enum (`morphism_grade` in allowed set, `provenance_sha256 == PROVENANCE_DIGESTS[provenance_key]`, `families == sorted({e["family"] for e in entries})`), and cross-check deserialized JSON against freshly recomputed `build_certificate()` / `build_periodic_table()` (plus add R5 negative tamper tests that recompute `result_sha256` on entry/witness corruption).

### Non-Blocking Advisories (`A1`–`A4`)

- **`A1` — Executed vs. Cataloged Claims on `README.md` & Table Entries (`README.md:39`, `periodic_table_of_invariants.json:62,106,117,128,139`):** Several entries cite broader constituent counts not directly executed in `periodic-table-invariants/verify_periodic_table_invariants.py` (`PT-06` `Delta_3` / `27871841005x at n=50`, `PT-10` `510/510` / `256/256` / `65536/65536`, `PT-11` `576/576` where module verifies `4` cases + tests add `2`, `PT-12` `276` cords, `PT-13` Petra `1/3 -> 64/1365`, and Euler-difference `casarabe_betti1 = 24 - 13 + 1`). Label the table honestly as *"`16` cataloged invariant entries backed by `61` in-module exact checks and constituent SHA-256 provenance"*, or add the concrete in-module checks cleanly.
- **`A2` — `schur_3x3_elim_last` Shape Guard (`verify_periodic_table_invariants.py:204-212`):** Calling `schur_3x3_elim_last([[1]])` raises raw `IndexError: list index out of range` rather than failing closed via `require_ok(...)` / `ValueError`.
- **`A3` — `cancellation_kappa_q` Docstring & `zu_beats_22_7_floor` Guard (`verify_periodic_table_invariants.py:95,241`):** Docstring states `floor(log2(kappa))` whereas `:100` intentionally clamps `bit_loss = 0` for `kappa < 1` (e.g., `kappa(1/3)=1/2 -> 0`, tested at `test_periodic_table_invariants.py:56-57`); clarify non-negative bit-loss clamping. Also tighten `:241` guard from `>= 4000` to `>= 4740` matching `README.md:15` (`>= 4,740x`). Also note `PT-16` structural hysteresis dissipation constants (`E_diss=96`, `E_el=36`) vs policy label `CPU_ONLY_PURE_Q_NO_ENERGY_CLAIMS`: clarify that `NO_HARDWARE_POWER_CLAIMS` refers to empirical energy telemetry, distinct from dimensionless structural hysteresis fractions.
- **`A4` — CLI Mutually Exclusive Flags & Conditional On-Disk Tests (`verify_periodic_table_invariants.py:849-856`, `test_periodic_table_invariants.py:117-125`):** Use `argparse.add_mutually_exclusive_group()` so `--json --periodic-table-json` cannot silently ignore `--json`, and clarify or assert JSON file presence when verifying committed artifacts.

---

## 2. Re-Executed Gate & File Manifest Evidence

| Gate | Scope / Command | Observed Result |
|---|---|---|
| **3-Mode Verifier Parity** | `/usr/bin/python3 {-I -B, -I -O -B, -I -B -W error} verify_periodic_table_invariants.py` | **RC=0 ×3**, identical stdout SHA-256 `bb0ae54da28793dc2b59fa3e23bf53fd0ef2fa696e2e6e3457f1399b09ee995a` |
| **3-Mode Test Suite** | `/usr/bin/python3 {-I -B, -I -O -B, -I -B -W error} test_periodic_table_invariants.py` + `aletheia-py -I -B` | **RC=0 ×4**, `0` stdout bytes (`--check`, `--json`, `--periodic-table-json` match on-disk files) |
| **Mutation Testing** | `aletheia mutate --work-root . --test-cmd "/usr/bin/python3 -I -B periodic-table-invariants/test_periodic_table_invariants.py" --max-mutants 0 periodic-table-invariants/verify_periodic_table_invariants.py` | **`75 / 75 = 100.0%` killed (`0` survived)**; `BOOLOP_COUNT = 5` |
| **Static Audit Check** | `aletheia audit-check .` & `periodic-table-invariants` (`--lean-audit --strict-ancestors --strict-unseeded`) | **PASS** (`5`/`6` files scanned, `0` CRLF, `0` pycache, `0` leaks, `0` bare asserts, `2/2` R4 PASS) |
| **Merge-Tree Check** | `git merge-tree --write-tree <ref> HEAD` across `origin/main` + all remote branches (`pr-1..pr-4, pr-8, anthology, c0ntinuum`, etc.) | **`RC=0` across all `13` remote refs**, `DIRTY=0`, `PYC=0` |

### Audited Commit File SHA-256 Digest Table (`dfa9c94c4585f91cf31977acb8c2bc64be18bbf1`)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `periodic-table-invariants/periodic_table_certificate.json` | `78` | `2,635` | `63e17ea2093a2497d1b1d6514bbb403618b2aadd889f72fe8ed9d35ab30b6797` |
| `periodic-table-invariants/periodic_table_of_invariants.json` | `205` | `11,191` | `cb09c3d9dd27969c042106aa7841e916773c3f81bedfdd821277cabe105ced57` |
| `periodic-table-invariants/README.md` | `57` | `6,059` | `af3f774f91cafa8c0bfec6c8a129135a886e834067c7fae088bdcb62a0ded23d` |
| `periodic-table-invariants/test_periodic_table_invariants.py` | `199` | `9,571` | `d311563cc16611b956b4e9d400896e1a8745392dfd4774b60224d47ac474c87a` |
| `periodic-table-invariants/verify_periodic_table_invariants.py` | `861` | `41,263` | `f3ebc632e9a82f6d631a1f4155d08bd7f71dfd44a805d14748415b2e1e32a483` |

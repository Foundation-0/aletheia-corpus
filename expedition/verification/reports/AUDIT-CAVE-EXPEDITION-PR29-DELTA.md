# External & Deterministic Audit — `Foundation-0/cave-expedition#29` (Delta)

- **Target:** `Foundation-0/cave-expedition#29` (`symbiosis/historical-operators`, `isPrivate == false`)
- **Commit Reviewed:** `eed611b52d6b42436b3d51028c6d963fa0bdfb68`
- **Auditor Provenance:** External deterministic suite (`aletheia` audit-check / mutate / BoolOp / `3× -I` parity) + external reviews (`claude 2.1.332` `sonnet`, `vibe 3.1.4` `deepseek-v4-1-flash-1017`), with all external claims verified directly on disk
- **Verdict:** **`PASS`**

---

## 1. Delta File SHA-256 Manifest

| File | SHA-256 |
|---|---|
| `symbiosis/historical-operators/verify_historical_operators.py` | `b1cb1f12f3f79413248c493eaa48f59748e434b37ce386f220f6da6807936045` |
| `symbiosis/historical-operators/test_historical_operators_r5.py` | `b7b7dae24558522efa002259d5b87d0f134c3c6f85d96d879d97e257231fdc98` |
| `symbiosis/historical-operators/historical_operators_certificate.json` | `a7b536a137ea8c781007a630d968d0d06801b64151ca73fe7f92085cfb9f3d60` |
| `symbiosis/historical-operators/HISTORICAL_OPERATORS_REPORT.md` | `e7d41024145abee66fc861d494abb98b9e4a62dc07ab765e8da870c5a6e2f0ce` |
| `symbiosis/historical-operators/README.md` | `7d125d7c9b4dd1cc9d87ac3df7595f84aebe865f20e978aeaef12ce92df61219` |
| `.github/workflows/verify.yml` | `06d1786f0f00b84098c7461572b004e82d699aaa4b55c455a432c50e7e0fb4fb` |
| `AGENTS.md` | `9afbdddc85b2c006f700c37f211512ed0d39756fc94e068d481bae2ff1946753` |

---

## 2. Deterministic & Mutation Verification Gates (`ALL PASS`)

1. **Mergeability:** `3 / 3` live `git merge-tree --write-tree RC=0` against `main`, `pr-26`, and `pr-27`.
2. **`3× -I` Isolated Parity & Byte-Exact Serialization:** `verify_historical_operators.py --check` (`-I -B`, `-I -O -B`, `-I -B -W error`) produces bit-identical output (`ac2b86db...`); `--json` matches `historical_operators_certificate.json` byte-for-byte (`cmp` exit 0); `test_historical_operators_r5.py` passes `10 / 10` across all `3` isolated modes (`SCRIPT_DIR` explicitly prepended to `sys.path` at lines `24–26` so `-I` / `-P` imports cleanly).
3. **Scoped `aletheia audit-check`:** `PASS` (`passed: True`, `leak_count: 0`, `bare_assert_count: 0`, `r4_scripts_checked: 2`, `r4_scripts_passed: 2`, `lean_findings_count: 0`, `ancestor_permission_findings_count: 0`, `safety_findings_count: 0`, `path_findings_count: 0`).
4. **Mutation Gate (`aletheia mutate --guards require_ok --max-mutants 0 --timeout 25 --workers 4`):** **`238 / 238 = 100.0%` KILLED** (`0` survived, `truncated: False`).
5. **AST `BoolOp` Mutation Sweep:** **`16 / 16 = 100.0%` KILLED** (`0` survived).

---

## 3. External Review Cross-Check & On-Disk Verification

Two independent read-only external reviewers (`sonnet`, `deepseek-v4-1-flash-1017`) audited the diff across on-disk anchor binding, strict JSON/raw-byte verification, CI wiring, mutation attribution, and the Gier conductance clarification. Every external item was verified directly against the checkout:

- **Sound Anchor Binding & Unbound-Hash Removal:** `compute_on_disk_anchor_digests()` actively re-hashes `verification/checks/check_003_seam01_ropt.py` (`ae239507fecea4fdd9d5d0ef2e298483ddf040067b5987dffdeb684873feac86`) from raw bytes, validates `is_hex64()`, and checks via `hmac.compare_digest()`. `PROVENANCE_ARTIFACT_DIGESTS` / `provenance_digests` have zero remaining references across `symbiosis/historical-operators/` and `.github/workflows/`. Schema cleanly bumped to `cave-expedition.historical-operators-gate5.v2`, with `external_references_status = "CITED_EXTERNAL_NOT_REHASHED_HERE"` backed directly by `theorems.t1_schur_and_gate5.related_audits = ["AUDIT-002", "AUDIT-004", "AUDIT-017", "AUDIT-018", "AUDIT-019"]` and report prose citations.
- **Strict JSON & Raw-Byte Refusal:** `loads_strict_json()` rejects duplicate keys (including nested keys via `object_pairs_hook`), floats (`parse_float`), non-finite constants (`parse_constant`), BOM, and malformed UTF-8; `check_certificate_file()` refuses any 1-byte tamper and CRLF drift via SHA-256 comparison against canonical LF UTF-8 bytes.
- **Gier Siphon Ratios Clean:** `gier_conductances_9_8_7 == ["9/1", "8/1", "7/1"]` verified in `historical_operators_certificate.json`, `verify_historical_operators.py:16`, and `HISTORICAL_OPERATORS_REPORT.md:31`, with zero occurrences of `"9/1, 8/9, 7/9"` anywhere in the tree.
- **Non-Blocking Polish Notes (no correctness or security impact):**
  1. `HISTORICAL_OPERATORS_REPORT.md:67` describes "`check_certificate_file()` and `validate_certificate()` enforce: 1..6" collectively (`README.md:42` states the per-function split explicitly: `check_certificate_file()` handles 1 & 6 and delegates 2–5 to `validate_certificate()`).
  2. `check_certificate_file()` runs `validate_certificate()` directly and again via `format_canonical_certificate_json()` (`2×` oracle evaluation), and `verify_core_invariants()` computes the on-disk anchor hash before comparing anchor key sets.

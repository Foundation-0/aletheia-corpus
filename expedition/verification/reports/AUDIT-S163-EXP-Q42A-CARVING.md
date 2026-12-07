# External, Hardened, & Deterministic Delta-4 Audit — `Track S163` (`EXP-Q42a` × `Model Carving`, `#4226`)

- **Target Track:** `track-s163-ternary-a16-vs-carving-lockout/` (`10` delivered files; CPU-only, `0` `.lake/`, `0` `__pycache__/`, `0` symlinks)
- **Authoring & Remediation Chain:** Disjoint external implementation/remediation via `claude` (`2.1.332`; Delta-4 Zone-B strict type-equality fix on `verify_s163_ternary_a16_carving.py`, `test_s163_ternary_a16_r5.py`, and `REPORT_S163_TERNARY_A16_CARVING.md`, leaving `lean/*` and `s163_ternary_a16_carving_certificate.json` byte-identical).
- **Delta-4 SHA-256 Manifest (`10/10` Verified; `9/9` Match `REPORT_S163_TERNARY_A16_CARVING.md:44-54` + Report Digest):**
  - `verify_s163_ternary_a16_carving.py`: `e7efa39fcd05703e3851dc2a4a079487e81780a0e080d0ca328aaa7c7bb64967` (`42,651` B)
  - `test_s163_ternary_a16_r5.py`: `ea8f1615086fe60e4735d1efce033c1da24f5639e9b9248291e3256f2eb02eff` (`55,642` B)
  - `REPORT_S163_TERNARY_A16_CARVING.md`: `f071ae4cccc59577963b40891fa5b3b0ec54ba5054c8ef3ba13aaa5ce4383b00` (`16,775` B)
  - `s163_ternary_a16_carving_certificate.json`: `000b7b02ec6a14470971656957d1159937b9b590b5e6d5731b24a4b35b55d70e` (`4,607` B; `payload_sha256 = b45432ea7bb4993f1848b170d97878983d532f66eceb79032d408763b09538b4`)
  - `lean/TernaryA16Carving.lean`: `a5ccb06ae1086e4162229c6b40415f2579ce6285d98c754bd08e21b50185a4ee`
  - `lean/TernaryA16Carving/Basic.lean`: `7edf64183cf7ce16ffef2b131cac4d9b2ce4720b6498eb5154e05afcef031044`
  - `lean/AxiomAudit.lean`: `9371b341dd12758d43d172836075f82c585f9381f823afd8a9c1186fb6128a32`
  - `lean/lakefile.toml`: `41ba43ddcf97936449349fe844b1db5df0bdb3ee8e7ebae9238e1e67745b3f77`
  - `lean/lake-manifest.json`: `6b18df873b64c87c1af88379adc8297f603d3051b28f6ebd9085285e68024eb2` (`"packages": []`)
  - `lean/lean-toolchain`: `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` (`leanprover/lean4:v4.36.0`)
- **Disjoint External Audit (`mistral-large-4-0`, `vibe` strict read-only `--enabled-tools read_file` on `/dev/shm/cr_s163_d4`, disjoint from Gemini, author `claude` `2.1.332`, and Delta-3 `qwen4-max`):** **`VERDICT: PASS | HIGH: 0 | MED: 0 | LOW: 2`**
- **Final Combined Verdict (`#4100`):** **`PASS`** (`HIGH 0 · MED 0 · LOW 2`)

---

## 1. Delta-4 Zone-B Type-Strict Hardening Verified Closed

- **Prior Blocker (`bool`-for-`int` Spoof Bypass):** In Delta-3, `verify_s163_ternary_a16_carving.py` used `cert == payload`, allowing re-encoded JSON certificates substituting `false`/`true` for integer `0`/`1` fields (such as `"pillar1_a16_complement": {..., "syndrome_0x0000": false, ...}`) to exit `RC=0` (`PASS`).
- **Delta-4 Fix (`verify_s163_ternary_a16_carving.py:760-778, 1131`):** Added recursive `_json_exact_equal(lhs, rhs)` enforcing `type(lhs) is not type(rhs)` at every node (`dict` sorted keys + values, `list` lengths + elements, exact scalar equality) with `0` `ast.BoolOp`, `0` `ast.Assert`, `0` floats, and `0` `/`. Replaced `cert == payload` with `_json_exact_equal(cert, payload)` in `run_cli`.
- **R5 Test Coverage (`test_s163_ternary_a16_r5.py:954-1015, 1037-1040`):** Suite expanded `26 -> 29` tests (`TestExactJsonEqual` covers scalar/container type mismatches, dict key-type/key-set mismatches, list mismatches, all `20` bool/int spoofable certificate leaves in both orders, CLI subprocess `bool_spoof.json` rejection, in-process `main` list-element & bool-to-int spoofs, and an AST pin tying `CERT_MISMATCH` to `_json_exact_equal(cert, payload)`).
- **Live Adversarial CLI Repro Post-Delta-4:** Submitting `"syndrome_0x0000": false` to `python3 -I -B verify_s163_ternary_a16_carving.py --check <spoof.json> --json` now exits **`RC=2`**, empty stdout, single-line stderr JSON:
  `{"code":"CERT_MISMATCH","message":"CERT_MISMATCH: certificate mismatch","status":"FAIL"}`.

---

## 2. Deterministic, Live Lean 4.36.0, & Mutation Verification Matrix

| Check | Result | Details |
|---|---|---|
| Artifact SHAs (`10/10`) & residue | **`PASS`** | Exact `9/9` manifest match to `REPORT_S163_TERNARY_A16_CARVING.md:44-54` + report SHA `f071ae4c...`; `0` `.lake/`, `0` `__pycache__/`, `0` symlinks |
| `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** | `--check --json` bit-identical `000b7b02ec6a14470971656957d1159937b9b590b5e6d5731b24a4b35b55d70e` (`×3`); `test_s163_ternary_a16_r5.py` `29/29 OK ×3` (`0` skips) |
| `RO` (`chmod -R a-w`) & `RW` `--live-lean` (`Lean 4.36.0`) | **`PASS`** | Cold build & `#print axioms` (`36/36` theorems, pure-`Init`, `0` `Classical.choice`, `0` `sorry`) both `RC=0` with bit-identical stdout `000b7b02...` and `0` `.lake/` residue |
| `aletheia audit-check` (with `--scripts`) | **`PASS`** | `10` files, `2/2` R4 scripts bit-identical (`90cb9efdccd92ee62fea4c4592c214e9bf8f1f761a613f6afb525e3ad626ea33`, `0209ff449490dac559db5ea3c68704c80459cfe81392e51dc252a5b8252ded6c`), `3` Lean files clean, `0` leaks/findings/notices |
| AST & Live `BOOL_SPOOF` CLI Probe | **`PASS`** | `verify_s163`: `0` `BoolOp`, `0` `Assert`, `0` `Div`, `0` `float`; `bool_spoof` `--check` -> **`RC=2`** single-line JSON `CERT_MISMATCH` |
| Dual `aletheia mutate` (`--max-mutants 0 --timeout 45 --workers 12`) | **`326/326 (100.0%)`** | Default: **`163/163`** (`0` survivors, `null_mutant: passed`, `truncated: False`); `--guards require_ok`: **`163/163`** (`0` survivors, `null_mutant: passed`, `truncated: False`) |

---

## 3. Non-Blocking Observations (`LOW 2`, Disjoint Audit)

- **`[LOW-1]` `verify_s163_ternary_a16_carving.py:765`:** `_json_exact_equal` calls `sorted(lhs)` / `sorted(rhs)` on dict keys; mixed non-comparable key types (`{1: "x", "a": 2}`) would raise `TypeError` in direct Python calls, unreachable through CLI (`parse_strict_json` yields only `str` keys and `build_payload` uses only `str` keys).
- **`[LOW-2]` `verify_s163_ternary_a16_carving.py:1113`:** `argparse` flag/positional misuse exits `RC=2` with multi-line argparse usage on stderr rather than single-line JSON (`VerifyError`, `RecursionError`, `OSError`, and `SubprocessError` paths all emit single-line JSON `RC=2`).

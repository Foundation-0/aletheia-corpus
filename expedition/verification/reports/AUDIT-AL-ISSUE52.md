# AUDIT-AL-ISSUE52 — Independent Clean-Room Audit of `Foundation-0/aletheia#52` (`fix/issue52-track-s38-followups @ 3fbdbe82`)

- **Audit ID:** `AUDIT-AL-ISSUE52`
- **Auditor:** `torus-content` (isolated `0o700` snap deleted immediately post-audit; source clone strictly read-only, verified untouched `HEAD=3fbdbe8238c5310131c6450a985b30421f67b197`, `DIRTY=0`, `PYC=0`; `0` GitHub pushes/writes)
- **Target Branch & Commit:** `publish/aletheia-issue52-s38/` on `fix/issue52-track-s38-followups`
  - `HEAD`: `3fbdbe8238c5310131c6450a985b30421f67b197` (`DCO=1/1`, `Signed-off-by` present, `Closes #52`)
  - `PARENT` (`origin/main`): `e750006f6bd81f61718eb6195c7ef788f857fef8` (`AHEAD=1`, strict FF off `origin/main`)
  - `TREE`: `8e40b2ef392f337722b6053a0dea7ccba348f309`
  - **Diff Scope:** Strictly `5` modified files (`+391 / -225`) under `evidence/track-s38-silq-nested-boundary-calculus/` (`0` touches outside Track S38)
- **Oracle Class / Verdict:** `exact` / **`VERIFIED`** (`0` defects across all `#52` items `#1–#3, #5–#8`; cleared for Ready PR push to `Foundation-0/aletheia`!)

---

## 1. Audited 5-File Manifest (Bit-Identical Verified)

- **Certificate Digests (`silq_boundary_calculus_certificate.json`, `0o600`):**
  - `payload_sha256`: `91ac5b40769311c08ec078f5bc5a62115a28acd702cc3009f980992f0ec9b6f3`
  - `certificate_sha256`: `d77315e20ef313ef4f7d2971515fc5f16c6a7e95ef1b3edbdde35a2c060413ea`
  - `canonical_sha256` (no trailing LF): `a038edf68b3ce4539d7c52bd55ffea6da9b0c9b298336ed3e6a8940a1f50cf2c`
  - `file_sha256`: `0f294a81f8523d630fd7da8369590d500867247956d686933dcfe25cf5a39c92`

| File (`evidence/track-s38-silq-nested-boundary-calculus/`) | Lines | Bytes | Mode | SHA-256 |
| :--- | ---: | ---: | ---: | :--- |
| `silq_boundary_calculus_oracle.py` | `1,693` | `71,256` | `0o644` | `6c10f2d18cee35fc466beaf6579af8d005f74a4ee15e02b6622bda57e7a216dc` |
| `silq_boundary_calculus_audit.py` | `815` | `36,152` | `0o644` | `0ff7f48f380ee93a6a9408eeb60a6b4b1c3af474a85a7ef0f81923fd24a9f237` |
| `test_silq_boundary_calculus_r5.py` | `1,214` | `80,251` | `0o644` | `2f6c2dd1b0394879ad811bebd0b902a86822f9e2f87bf8eefc086f8437929a0f` |
| `silq_boundary_calculus_certificate.json` | `1` | `11,520` | `0o600` | `0f294a81f8523d630fd7da8369590d500867247956d686933dcfe25cf5a39c92` |
| `SILQ_BOUNDARY_CALCULUS_REPORT.md` | `136` | `20,933` | `0o644` | `b7420a28f9969792bfd1138d0eccacfb5e4d62379e35856f636a79e30e26cff3` |

---

## 2. Item-by-Item Verification Against `Foundation-0/aletheia#52`

| `#52` Item | Requirement | Independent Verification Receipt | Status |
| :--- | :--- | :--- | :--- |
| **`#1`** | Narrow Pillar 3 claims; remove undefined `Portal 35`/`36` & "dual faces"; document DJ manual `CNOT` outside Pillar 2's checker | `0` hits for `Portal 35`, `Portal 36`, `dual faces` across report. Purity drops `1 -> 1/2` and `1 -> 5/8` verified. Both manual `CNOT` double-apply and exact report DJ sequence (`alloc_q H; H(O); CNOT(O->H); Z(H); forget(H); H(O)`) independently probed against `typecheck_silq_program` -> cleanly rejected with `UNCOMPUTATION_FAILED`. | **PASS** |
| **`#2`** | Scope Pillar 4 `n=1..20` to dense representation sizes; cite Gottesman–Knill; rename misleading keys | Renamed `nested_simulation_table_n1_to_n20` -> `dense_statevector_size_table_n1_to_n20` and `algebraic_group_isomorphic_l0_l2` -> `generators_unitary` across oracle, auditor, tests, cert, and report. Report explicitly cites Gottesman (1998) & Aaronson–Gottesman (2004) stabilizer simulation for Clifford circuits (`bell_pair`, `ghz_3q`). | **PASS** |
| **`#3`** | Honest `N0` default with prior-art anchors; stop hardcoding `"N1"` in validator | Certificate emits `novelty_classification = "N0"` with `5` exact `N0` prior-art anchors (Kliuchnikov–Maslov–Mosca 2013, Giles–Selinger 2013, Bichsel et al. PLDI 2020, Gottesman–Knill 1998/2004, Landauer 1961). Probed `_validate_payload_structure`, `validate_certificate_payload(full_replay=False)`, and `secondary_audit_payload`: ALL `3` valid tiers (`"N0"`, `"N1"`, `"N2"`) accepted structurally (`full_replay=True` accepts `"N0"` and rejects `"N1"`/`"N2"` with `RECOMPUTATION_MISMATCH`); `"N9"`, `""`, `[]`, `0`, `True`, `None`, and `_EvilStr("N0")` ALL rejected cleanly with `INVALID_PAYLOAD_META`. | **PASS** |
| **`#4`** | Track tests & `--check` in CI | Already wired via `.github/workflows/aletheia-ci.yml` (`#50`); report §Pillar 5 documents CI job accurately. | **PASS** (already closed) |
| **`#5`** | Fix Test 98 infinite hang on failing `renameat2`; explicit `skipTest` on non-Linux/missing/failing + symlinked `TMPDIR` | Verified `test_live_renameat2_toctou_race` uses synchronous first-call probe, explicit `unittest.skipTest`, `daemon=True` swapper bounded by `monotonic_ns` deadline + 100 consecutive-failure cap, and `_require_real_tmpdir_or_skip`. Live execution of `test_renameat2_missing_or_failing_skips_without_hanging` (failing `renameat2=-1`, missing attr, `darwin`) passed in **`0 ms`** with zero hang or lingering thread; full live Linux `renameat2` race passed (`>= 500` swaps, `0` canary leaks). | **PASS** |
| **`#6`** | Remove uncited `BoolOp 131/131` / `fuzzer 77/77` / `S19c` / `SUBCOND` receipts | Verified `0` hits for `BoolOp`, `131/131`, `77/77`, `S19c`, `SUBCOND`, `AUDIT-\d+`, `test_28`, `/dev/null`, `/home/`, or `/Users/` across all `5` S38 files. All report commands are directly runnable in-repo. | **PASS** |
| **`#7`** | Correct 9-gate list to `(X, Y, Z, H, S, T, CNOT, CZ, CCX)` (`CZ`, not `I`) | Verified `[g["gate"] for g in p1["gate_certifications"]] == ["X", "Y", "Z", "H", "S", "T", "CNOT", "CZ", "CCX"]`, matching report §Pillar 1 verbatim. | **PASS** |
| **`#8`** | Honest toy 7-op IR description; fix `CNOT`/`CZ` `const`-control inconsistency; document `!B`/`B` deviation from Silq `!τ <: τ` | Report §Pillar 2 explicitly describes a 7-op dictionary IR modelled on Silq annotations (not `silq-lang/silq`) and notes strict `!B`/`B` separation. Live adversarial probes confirmed BOTH `CNOT` and `CZ` accept `const B` controls with non-`const B` targets (`well_typed=True`), while rejecting `const B` targets (`CONST_MODIFICATION_FORBIDDEN`), `CZ` with both `const` (`CONST_MODIFICATION_FORBIDDEN`), single-qubit `Z` on `const` (`CONST_MODIFICATION_FORBIDDEN`), and `!B` control on `CZ` (`TYPE_MISMATCH`). | **PASS** |

---

## 3. Clean-Room Verification Receipts

- **4-Mode Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`):**
  - `tests/run_all.py`: **`168 / 168 OK` ×4** (`17.6–19.4 s`).
  - `silq_boundary_calculus_audit.py --standalone --json`: bit-identical `0f294a81f8523d630fd7da8369590d500867247956d686933dcfe25cf5a39c92` ×4 (`== committed silq_boundary_calculus_certificate.json`, `0o600`).
  - `silq_boundary_calculus_audit.py --check silq_boundary_calculus_certificate.json`: `OK` ×4 (`payload_sha256=91ac5b40...`, `certificate_sha256=d77315e2...`).
  - `test_silq_boundary_calculus_r5.py`: **`15 / 15 OK` ×4** (`0.94–0.98 s`).
- **Live `aletheia mutate --max-mutants 0 --work-root . --add-cwd` (`-I -O -B -W error`):**
  - `silq_boundary_calculus_audit.py`: **`89 / 89` (`100.0%`, `survived=0`, `truncated=False`) KILLED**
  - `silq_boundary_calculus_oracle.py`: **`120 / 120` (`100.0%`, `survived=0`, `truncated=False`) KILLED**
  - Combined: **`209 / 209` (`100.0%`, `0` survivors)**
- **Static, AST, & `audit-check` Hygiene:**
  - Repo `python3 -B -m aletheia audit-check . --strict-ancestors`: **`PASS`** (`0` findings).
  - Isolated S38 `audit-check . --strict-ancestors --safety-scan --scripts silq_boundary_calculus_audit.py test_silq_boundary_calculus_r5.py`: **`PASS`** (`0` findings).
  - Across all `3` `.py` files: `0` AST float literals, `0` `float()` calls, `0` bare `assert`s, `0` AST `.isdigit()`/`.isnumeric()`/`.isdecimal()` calls, `0` `secret*` variable/arg names (only stdlib `secrets` import for temp file naming), `0` `/dev/null`, `0` `/home/`/`/Users/`, `0` CRLF, `0` `__pycache__`.
- **Read-Only `git merge-tree --write-tree` Matrix:**
  - `origin/main` (`e750006f`): **`RC=0`** (`tree=8e40b2ef...`)
  - `origin/pr-31` (`86373326`): **`RC=0`** (`tree=a624abc7...`)
  - `origin/pr-32` (`799d1a57`): **`RC=0`** (`tree=39729f5e...`)
  - `origin/pr-35` (`c5a5513b`): **`RC=0`** (`tree=f7fcf5cd...`)
  - `origin/pr-53` (`73d4cef4`): **`RC=0`** (`tree=f8c5f192...`)
  - `origin/pr-34` (`b1d69d78`): `RC=1` solely due to remote `#34`'s pre-existing `aletheia/audit_check.py` hunk vs `origin/main` (`e750006f`) — **`0` file overlap** with `evidence/track-s38-silq-nested-boundary-calculus/`.

---

## 4. Final Ruling

**`VERIFIED` — `0` defects.** Branch `fix/issue52-track-s38-followups @ 3fbdbe8238c5310131c6450a985b30421f67b197` cleanly resolves every actionable item in `Foundation-0/aletheia#52` and is cleared for Ready PR push.

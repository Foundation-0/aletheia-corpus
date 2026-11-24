# AUDIT-154R2 — Independent Clean-Room R2 Sign-Off: Track S54 (`Silq × CS-21` Boundary Compiler + Live `Lean 4.36.0` Kernel Theorems)

- **Audit ID:** `AUDIT-154R2` (R2 Clean-Room Re-Verification of `AUDIT-154`)
- **Date (UTC):** `2026-11-24`
- **Target Staging Repo:** `publish/aletheia-s54-silq-cs21/` (`Foundation-0/aletheia`, branch `evidence/track-s54-silq-cs21-boundary-compiler`, `Refs #27`)
- **Cross-Checked Source Directory:** `track-s54-silq-cs21-boundary-compiler/`
- **Frozen Commit:** `8a31a306dacefef8b363e83c242c8a5cf00e0c60`
  - **Parent:** `e750006f6bd81f61718eb6195c7ef788f857fef8` (`origin/main`)
  - **Tree:** `4c595ebf9f4009413f64634f4994fbf7f125345a`
  - **DCO:** `1/1` (`Signed-off-by` present), strictly additive `6 files changed, +3,159 / -0` exclusively under `evidence/track-s54-silq-cs21-boundary-compiler/`
- **Method:** Zero-shared-code clean-room verification inside an isolated `0o700` ephemeral snapshot (`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`, `-I -B` / `-B`), with both source repositories strictly read-only (`DIRTY=0`, `PYC=0`, `0` GitHub pushes) and the temporary snapshot deleted immediately after verification (`SNAP_EXISTS=NO`).
- **Final Verdict:** **`VERIFIED`** (`0` blocking defects; all `3/3` `AUDIT-154` findings **`S54-VER-01`**, **`S54-VER-02`**, and **`S54-VER-03`** independently verified **CLOSED**; cleared for immediate live `Foundation-0/aletheia` Ready PR publication).

---

## 1. Frozen 6-File Manifest & Source Parity (`6/6 cmp -s` Bit-Identical)

Every file in `publish/aletheia-s54-silq-cs21/evidence/track-s54-silq-cs21-boundary-compiler/` matches `track-s54-silq-cs21-boundary-compiler/` byte-for-byte (`6/6 cmp -s PASS`), and all three frozen core artifacts (`SilqCS21Boundary.lean`, `silq_cs21_compiler_oracle.py`, `silq_cs21_compiler_certificate.json`) remain unchanged from R1:

| File | Lines | Bytes | Mode | SHA-256 | `cmp -s` vs Source |
| :--- | ---: | ---: | :---: | :--- | :---: |
| `SilqCS21Boundary.lean` | `264` | `11,742` | `0o644` | `0eadcefe247c0ef526b9814b62541641508515a488826a4bf86e6b7b527b0554` | `MATCH` (R1 frozen) |
| `silq_cs21_compiler_oracle.py` | `957` | `41,915` | `0o644` | `6b0ccc2578c1c672517e3e952ba0d5a8ca260805d2fe9518d3798c34483b7a94` | `MATCH` (R1 frozen) |
| `silq_cs21_compiler_audit.py` | `933` | `37,316` | `0o644` | `d1e414f55b0c23113627a44d1a58d32b06190ffc3fb9866f5bb6e98efa3ee3f6` | `MATCH` |
| `test_silq_cs21_compiler_r5.py` | `903` | `56,510` | `0o644` | `b0f6a0affb70eb8cbea08ffac2fbaee411e336a5ae168ad0530d77f718624798` | `MATCH` |
| `silq_cs21_compiler_certificate.json` | `1` | `12,813` | `0o600` | `94b9c34f196afc031e6169032eb42d2fe2ddd120d2dc137bc52c0ee2bebf3850` | `MATCH` (R1 frozen) |
| `SILQ_CS21_COMPILER_REPORT.md` | `101` | `14,481` | `0o644` | `d25c628a5976acca053833d9214f8dfab65fcbd5354ef404e942ae7a29852b57` | `MATCH` |

---

## 2. Independent Zero-Shared-Code Closure Verification (`S54-VER-01` – `S54-VER-03`)

All three R1 defects from `AUDIT-154` were independently reproduced with clean-room adversarial probes (zero shared test code) inside the isolated snapshot:

1. **`S54-VER-01` — CLOSED (`cost_model_weights.landauer_and_bracket_q` re-signed forgery):**
   - Mutated `landauer_and_bracket_q` to `["1/0", "1/0"]` and re-signed both `payload_sha256` and `certificate_sha256` using exact compact canonical JSON (`sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False`). Rejected cleanly with typed `SilqCS21Error(code="INVALID_RATIONAL")` on **both** `verify_certificate_dict(..., full_replay=False)` (`FR0`) and `secondary_audit_payload(...)` (`SEC_DIRECT`).
   - Mutated `landauer_and_bracket_q` to `{"forged": "completely_arbitrary"}` and re-signed. Rejected cleanly with typed `SilqCS21Error(code="INVALID_SCHEMA_LIST")` on **both** `FR0` and `SEC_DIRECT`.
   - **Exhaustive Leaf Tamper Walk:** Mutated every single leaf in `payload` (`431/431` leaves across `bool`, `int`, `str`, and `None`), re-signed both digests for each mutant, and checked both `FR0` and `SEC_DIRECT`: **`431/431` killed on BOTH `FR0` and `SEC_DIRECT` (`0` bypasses, `0` raw exceptions)**.
2. **`S54-VER-02` — CLOSED (`secondary_audit_payload` direct Python-API type/subclass/bool smuggling):**
   - Same-value `float` (`4010.0` at `pinned_integer_identities.cs21_circuit_a_hi10` and `[1.5, 1.5]` at `landauer_and_bracket_q`): rejected with `FORBIDDEN_JSON_TYPE`.
   - Primitive/container subclasses (`SubInt(4010)`, `SubStr(...)`, `SubList(...)`, `SubDict(...)`): all `4/4` rejected with `FORBIDDEN_JSON_TYPE`.
   - `bool`-for-`int` smuggling (`True == 1` / `False == 0` across `10/10` integer `0`/`1` leaves): **`10/10` killed** with typed `SilqCS21Error` (`0` bypasses).
3. **`S54-VER-03` — CLOSED (stale `$PWD` inode guard + `5/5` report manifest + public prose hygiene):**
   - **Inode-matched `$PWD` guard:** Passing an unrelated `PWD=<stale_other>` with `cwd=<real>` passes (`rc=0`), whereas passing a symlink `PWD=<sym>` whose resolved `(st_dev, st_ino)` matches `cwd=<real>` fails closed (`rc=2`, `SYMLINK_PATH_REFUSED`).
   - **Report Manifest & Hygiene (`SILQ_CS21_COMPILER_REPORT.md`):** All `5/5` manifest table rows (`SilqCS21Boundary.lean`, `silq_cs21_compiler_oracle.py`, `silq_cs21_compiler_audit.py`, `test_silq_cs21_compiler_r5.py`, `silq_cs21_compiler_certificate.json`) match exact line count, byte size, mode, and SHA-256 (with `SILQ_CS21_COMPILER_REPORT.md` itself as the 6th file). Zero off-PR/internal tags (`Portal \d+`, `Track S\d+`, `AUDIT-\d+`, `S19c`, `5-Mode`, `SWAP + SUBCOND`, `-I -O -B -W error`, `test_28`, personal paths, or null-device path literals): `hits={}`.

---

## 3. Live `Lean 4.36.0`, Parity, Fuzzer, Mutation, `BoolOp`, `audit-check` & Merge-Tree Receipts

| Gate | Exact Command / Scope | Result |
| :--- | :--- | :--- |
| **Live `Lean 4.36.0` Kernel** | `lean SilqCS21Boundary.lean` | **`rc=0`**, `0` warnings, `0` imports/`sorry`/`native_decide`; all `7/7` `#print axioms` strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$ |
| **AST Purity Scan** | All `3` Python files (`oracle`, `audit`, `test_r5`) | `floats=0`, `asserts=0`, `isdigit=0`, `devnull=0` |
| **4-Surface v2.1 `zone_b_fuzzer`** | `CLI` (`25`), `VCD_FR1` (`19`), `VCD_FR0` (`19`), `SEC_DIRECT` (`19`) | **`82/82 PASS`** (`bypasses=0`, `crashes=0`) |
| **Repo `tests/run_all.py` ×4** | `-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B` | **`168 tests OK` ×4** (`tests_bare_asserts=0`) |
| **S54 4-Mode `-I` Parity** | `--standalone --json`, `--check --json`, `test_silq_cs21_compiler_r5.py` ×4 | `standalone = 94b9c34f...` (bit-identical to cert) ×4; `check = 72b7d6a9...` ×4; **`9/9 OK` ×4** |
| **Live `aletheia mutate`** | `--guards require_ok --max-mutants 0 --work-root . --add-cwd` | **`107/107` (`100.0%`, `survived=0`, `truncated=False`)** — `oracle.py` `35/35`, `audit.py` `72/72` |
| **Whole-File AST `BoolOp`** | `SWAP + SUBCOND_DEL` across every `ast.BoolOp` node | **`125/125` (`100.0%`, `surv=[]`)** — `oracle.py` `92/92`, `audit.py` `33/33` |
| **`audit-check` (Evidence Dir)** | `--lean-audit --strict-ancestors --safety-scan --scripts` (`aletheia-v2` & PR CLI) | **`PASS`** (`6`f, `3` py, `1` json, `1` lean `0` findings/`0` notices, `2/2` R4, `0` leaks/CRLF/pycache/safety/ancestors) |
| **`audit-check` (Repo-Wide)** | `--strict-ancestors` on full PR checkout snapshot | **`PASS`** (`141`f, `50` py, `11` json, `0` findings) |
| **Read-Only `git merge-tree`** | `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** (tree `4c595ebf9f4009413f64634f4994fbf7f125345a`) |
| **Clean-Room Hygiene** | Snap deletion & post-audit source inspection | `SNAP_EXISTS=NO`, `PUB_HEAD=8a31a306...`, `PUB_DIRTY=0`, `PUB_PYC=0`, `TRK_PYC=0` |

---

## 4. Conclusion

`publish/aletheia-s54-silq-cs21/ @ 8a31a306dacefef8b363e83c242c8a5cf00e0c60` passes every independent clean-room verification gate at `100.0%` with zero remaining findings (`S54-VER-01`, `S54-VER-02`, and `S54-VER-03` all closed). **Verdict: `VERIFIED`.**

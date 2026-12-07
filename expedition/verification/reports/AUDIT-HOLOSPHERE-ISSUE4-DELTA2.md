# Cross-Architecture External Delta Audit Report — `AUDIT-HOLOSPHERE-ISSUE4-DELTA2` (`Moissanite-Labs/holosphere`, `fix/issue-4-cert-ci-and-digests @ 7cc7c044`)

- **Audit ID / Queue Item:** `AUDIT-HOLOSPHERE-ISSUE4-DELTA2` (`#3729`; rebased onto live `origin/main @ 86ecda564c4781470734f70cef86f509bbfe4795`)
- **Repository / Commit:** `Moissanite-Labs/holosphere` (`isPrivate == false` verified), `7cc7c04438648d4aa6ec77f8d369ab7e35cf8e68` (`+1` DCO commit on live `origin/main`; `DIRTY=0`, `PYC=0`, `CU_DIFF=0`, `0` conflict markers)
- **Timestamp (UTC):** `2026-11-26T12:45:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `grok 1.0.92` (`-m grok-4.7-build-fast`) -> **`NEEDS_FIX`** (cleanly verified markers, prior `#6`/`#8`/`#10` disclosures, Zone-B scoping, `CU_DIFF=0`, Lean/receipt SHA-256s, and caught phantom RTX 3080 numbers)
  2. **Direct Router Verification:** Live `git grep`, `tests/run_all.py` ×3 `-I`, `lean/verify_holosphere_lean.py --check`, `lean/test_holosphere_lean_r5.py` (`15/15 OK`), `holosphere/kernels/ptxas_check.py --verify-receipts`, `holosphere/e2e_engine.py --verify-receipt --self-test`, `aletheia v1.4.0 mutate holosphere/kernels/ptxas_check.py`, `aletheia v1.4.0 audit-check --lean-audit`, live `/dev/shm` `git merge-tree`, and SHA-256 verification.

---

## 1. Overall Verdict: **NEEDS_FIX** (`1` documentation parity defect introduced in follow-up scope notes)

### Blocker (Caught Externally & Reproduced via Direct `git grep`)
1. **Unsourced RTX 3080 figure references in `README.md:62` and `holosphere/kernels/csrc/README.md:42`:**
   - `README.md:62` asserts: `Live RTX 3080 Laptop (GA104M) runtime figures in the table below (including 148,382.09 tok/s, 2.409× / 3.022×, 20.51 / 21.52 us/tok, 46,468 tok/s, 598.83 MiB, 1.24e-14 compile parity, BER canary 0 / 16 / 0.0 / 1, and 1.96e-7 vs FP64)...`
   - `holosphere/kernels/csrc/README.md:42` asserts the same list as `cited above`.
   - Direct `git grep -n -E '3\.022|598\.83|1\.24e-14|148,382\.09'` on `HEAD` shows **`3.022×`**, **`598.83 MiB`**, and **`1.24e-14`** appear **nowhere else in the repository** (not in `README.md:74-75`, where `S117/S118` cites `148,382 tok/s`, `2.409×`, and `S117 E2E` cites `3.064×` / `2.513×` / `2,768.90 MiB`; not in `csrc/README.md:1-41`; not in `mlos_zone_b_s117_e2e_engine.json`), while `148,382.09` appears at `csrc/README.md:18` but `README.md:74` prints `148,382`.
   - Fix `README.md:62` and `holosphere/kernels/csrc/README.md:42` to list only figures actually present in the accompanying rows/bullets (`148,382` / `148,382.09 tok/s`, `2.409×`, `3.064×` / `2.513×`, `2,768.90 MiB`, `20.51` / `21.52 us/tok`, `46,468 tok/s`, `1.431e-6`, `0.0` `compile(fullgraph=True)`, `<= 3.062e-4`, BER canary, `1.96e-7`), or cite their exact on-disk source.

---

## 2. Rebase Conflict Resolution & Core Gates (`PASS`)

| Gate | Result |
|---|---|
| Upstream fast-forward & diff hygiene | `HEAD^1 == live/main == 86ecda564c4781470734f70cef86f509bbfe4795`; `CU_DIFF=0`; `0` conflict markers; `0` hardcoded home-directory paths in diff |
| Merged `#6` / `#8` / `#10` disclosures + Zone-B scope | Preserved explorer link (`README.md:8-10`), `E2E` `"measured on pre-refactor sources..."` (`README.md:75`, `csrc/README.md:10,12`), `†` provisional-energy notes (`README.md:80`, `csrc/README.md:14`), Zone-B source/determinism-only scope, `include/razor_abi_4byte_sys.h` layout-compatibility note |
| Live upstream `merge-tree` (`/dev/shm` scratch clone) | `live/main` (`86ecda564c47`): **`RC=0`** (`75ac9250b1fd985d6e0e4e3e3e77f80f8b116b1`) |
| `tests/run_all.py` (3-mode `-I`) | **`42/42 PASS` ×3** (`summary_sha256 = 41221cfa...`) |
| Lean 4.36.0 & Receipt gates | `verify_holosphere_lean.py --check`: **`OK`** (`35f94fd6...`); `test_holosphere_lean_r5.py`: **`15/15 OK`** (`128.615s`); `ptxas_check.py --verify-receipts`: **`OK`**; `e2e_engine.py --verify-receipt --self-test`: **`PASS`** |
| `aletheia v1.4.0 mutate holosphere/kernels/ptxas_check.py` | **`26/26 = 100.0%`** (`survived = 0`) |
| `aletheia v1.4.0 audit-check --lean-audit` | **`PASS`** (`86` files, `5` Lean, `0` findings) |

### Verified Key File Digests
- `README.md`: `f206a1e73edc12b4199b86e56fe7e690d4f6ae3b0906a5d87466cde2c4518515`
- `holosphere/kernels/csrc/README.md`: `3d334b51b0fb83f5fb7af5efc4207bd22d0d480e51aaa4d0438967e3d91fe0d3`
- `lean/README.md`: `1c2de88549e45c6a1371c44f4e68268760da43be610ffc08a9b1809a9b181111` (`payload_sha256 = e2a15396...`, `certificate_sha256 = 35f94fd6...` match `lean/holosphere_lean_certificate.json`; `c989c697...` matches `mlos_zone_b_s117_e2e_engine.json:61`)
- `Makefile`: `c7c8e90ae0749ec8086bc3b6de6d1e8928357f0cea7816aed44f82bf4acffabc`
- `.github/workflows/ci.yml`: `5c06393cf64f0c6b5fa57df0188bb915f19a2735e39e1827ee990ff8a2a42109`
- `holosphere/kernels/ptxas_check.py`: `78a10677194390884d5fbeaf0c02c403cab51df2d70f475ffc6923d8334f2ac9`
- `holosphere/e2e_engine.py`: `b2c1a292261badbe9f1e18d1dd23b2e55d9993af117a8a09ecef0b342a3e3932`
- `holosphere/e2e_inference.py`: `9cd762010a8d90347f0dc4dea0070e4e95be172d0bb071318cbd356d34b146fb`

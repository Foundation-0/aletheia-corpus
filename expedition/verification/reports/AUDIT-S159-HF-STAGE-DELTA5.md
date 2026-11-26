# External & Deterministic Delta-5 Audit — `Track S159` & External HF Stage (`#4158`)

- **Audit ID / Queue Item:** `AUDIT-S159-HF-STAGE-DELTA5` (`#4158`, closing `MED-1` + `LOW-1` from `AUDIT-S159-HF-STAGE-DELTA4`)
- **Timestamp (UTC):** `2026-11-26T21:06:00Z`
- **Target Scope:**
  - `track-s159-holosphere-v4-15m-flagship/` (`8` files; untouched `verify_s159_holosphere_v4_15m_flagship.py @ dfd95906a470d43293d3894540f82e43562ecc7827c314151a482c00f17f1191`; updated `test_s159_r5.py` + `REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md`)
  - `<EXTERNAL_HF_RELEASES_DIR>/holosphere-v4-monarch2-sm86-15m/` (`11` files, untouched vs Delta-4 `SHA-256` manifest)
  - Snapshot parity verified live: `8/8` track SHAs + `11/11` `hf_stage` SHAs (`19/19` bit-exact match between real workspace dirs and read-only audit snapshot).
- **External Auditor Provenance:** `vibe` (`mistral-large-4-0 --thinking medium`, disjoint from Delta-3 `grok` and Delta-4 `claude`/`hermes`; zero model/harness identity inside external prompts):
  - Pass A (`track_s159`-only check confirming exact `S159_HF_STAGE_DIR` / `skipTest` / `REPORT` line parity and documenting that `hf_stage` verification lives in `modeling_holosphere_v4.py` rather than `verify_s159_holosphere_v4_15m_flagship.py`), followed by Pass B with real `hf_stage` mounted (`11/11` exact SHAs) -> **`Verdict: PASS`** (`HIGH 0 · MED 0 · LOW 0`).
- **Deterministic Environment:** `CUDA_VISIBLE_DEVICES=""` `PYTHONDONTWRITEBYTECODE=1` `OPENBLAS_NUM_THREADS=1`
- **Verdict:** **`PASS`** (Delta-4 `MED-1` + `LOW-1` closed cleanly; `[ship-approved]` HF Stage + Track `S159` preserved).

---

## 1. Audited `19`-File SHA-256 Manifest

### Track `S159` (`8` Files)

| File | SHA-256 |
|---|---|
| `PREREG_S159.md` | `6e14ec9c783cffc422cbe785b137ff75e10fea75fa81956b0318e13ce47accde` |
| `REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md` | `8c09861856b13381d4aa6acd1e92d474447ac6b859cfc4e055115f133f1bd4ec` |
| `ptxas_s159_zero_spill_receipt.json` | `6381f331c606585e89c8068c08bd87b30b88550691150f109bc81c32cde9c011` |
| `run_s159_flagship_v4_train_and_export.py` | `d2f7028a677d10adb27fbd4ccc0c2863a0e1fddf19d4b10add654f0fda93b470` |
| `s159_holosphere_v4_15m_flagship_results.json` | `2323d3734e2c6da7467e3629476c32b31a7abec8f3a3cac1c84e1b5aa71f565c` |
| `s159_monarch2_head_launcher_sm86.cu` | `c31ec24de0522c4bac4162732cd2d689acd22ab4a71bdf67a1412ad1b9df5464` |
| `test_s159_r5.py` | `33b288313e0ab78b1650dfb238c314d2986dee231807062c3267f921015fd3dc` |
| `verify_s159_holosphere_v4_15m_flagship.py` | `dfd95906a470d43293d3894540f82e43562ecc7827c314151a482c00f17f1191` |

### External HF Stage `holosphere-v4-monarch2-sm86-15m/` (`11` Files, Unmodified vs Delta-4)

| File | Bytes | SHA-256 |
|---|---:|---|
| `README.md` | 11,954 | `f7d781aec3315376087c8be364ea0237d03045da1cc27bd8809501e58e011c21` |
| `config.json` | 1,187 | `3dcd938395dbd7083a9aecd7d9745cff813d8e8ce618fd88870bd74d450fc741` |
| `kernels/holosphere_v3_infer_sm86.cu` | 45,497 | `e491702054a05bad01727ad1378a1eb88419c16d638b11a34f69d2c8d0b5f66e` |
| `kernels/holosphere_v4_monarch2_e2e_sm86.cu` | 29,074 | `cfde5389e00048a06a5e551c970d442a80b92ff8a255ad91e98e1ead85abd54c` |
| `kernels/holosphere_v4_monarch2_head_launcher_sm86.cu` | 6,536 | `c31ec24de0522c4bac4162732cd2d689acd22ab4a71bdf67a1412ad1b9df5464` |
| `kernels/ptxas_v4_head_zero_spill_receipt.json` | 991 | `fe87eb307cb9adc91b86099138639e5e489ccb6d2d44cf9c5c287772267d70b2` |
| `kernels/razor_abi_4byte_sys.h` | 12,657 | `b6e30ae8cf53983d4cfcc7979234ba9da2e3522b1252c88ca7a0d2f86dccfd3c` |
| `model.safetensors` | 8,904,848 | `aaf36f6772d39a3527055fe66170181cb3826c44246be787d04e23c34b8783d3` |
| `modeling_holosphere_v4.py` | 32,701 | `c534325c2a38ea26e2e13e9523529ed16776bf67621aa83d64e3887cf7a9d475` |
| `run_e2e_inference.py` | 8,146 | `f8b977b5ce71282911638818dff44d945258f9b80d763dc5746b574fc1c0a50a` |
| `verification_receipt.json` | 3,548 | `b59eac61f618271963eaaeaa8f36b01748f482dce2a4d4b9d4cb5edbdd296a15` |

---

## 2. Delta-4 Closure Verification (`MED-1` + `LOW-1`)

1. **`MED-1` Explicit HF Stage Resolution & Visible `skipTest` (`test_s159_r5.py:615-698`):**
   - `S159_HF_STAGE_DIR` explicit override is checked fail-closed via `self.fail` if empty, symlinked, non-directory, or missing `modeling_holosphere_v4.py`.
   - Live negative probes under GPU-venv CPU Python (`torch 2.15.0+cu132`, `safetensors 0.8.0`):
     - `S159_HF_STAGE_DIR=""` -> `FAILED (failures=1)`, **`RC=1`**;
     - `S159_HF_STAGE_DIR=/tmp/no_such_hf_stage_xyz` -> `FAILED (failures=1)`, **`RC=1`**;
     - Unset `S159_HF_STAGE_DIR` (sibling fallback) -> `Ran 5 tests in 5.966s OK` (`skipped=0`);
     - Valid `S159_HF_STAGE_DIR=<HF_STAGE>` (`×3`) -> **`5/5 OK`** (`12.516s`, `8.018s`, `6.310s`, `skipped=0`).
   - Under isolated stdlib Python without `torch`/`safetensors`: explicit `subTest("hf_stage")` reports **`Ran 5 tests ... OK (skipped=1)`** instead of silent pass, matching `REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md:89`.
2. **`LOW-1` `from_pretrained` + CLI Fail-Closed `ptxas` Error-Code Verification (`test_s159_r5.py:621-832`):**
   - `vibe` (`mistral-large-4-0`) confirmed mutual consistency across `hf_stage/kernels/ptxas_v4_head_zero_spill_receipt.json`, `hf_stage/modeling_holosphere_v4.py:628-703` (unconditional `_read_regular_bytes_safe`, `PTXAS_RECEIPT_SHA_PIN_MISSING`, schema/energy checks, `PTXAS_RECEIPT_SELF_HASH_MISMATCH`, `PTXAS_RECEIPT_BINDING_MISMATCH`), `test_s159_r5.py:621-832` (live `HoloSphereV4ModelError` + CLI `RC=2` zero-traceback assertions across all five missing/tampered/corrupted/unbound/unpinned modes), and `REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md:68-96`.

---

## 3. Deterministic, Mutation, & Hygiene Gates (All Executed Post-Delta-5 Edit)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| `aletheia audit-check` (Stdlib + GPU-venv) | `audit-check . --strict-ancestors --safety-scan --strict-unseeded --scripts verify_s159_holosphere_v4_15m_flagship.py test_s159_r5.py` | **`PASS ×2`** (`8` files, `2/2` R4, `0` leaks, `0` pycache, `0` bare asserts, `0` safety findings) |
| `3× -I` Verifier Determinism | `-I -B`, `-I -O -B`, `-I -B -W error` on `--check --require-verdict CONFIRMED --json` | **Bit-identical** (`f6a9c3c2554e73ee72cb41471064255bd394603978c05f1e8125187f551ee095` ×3) |
| R5 Unit Suite (`3× -I` stdlib) | `-I -B`, `-I -O -B`, `-I -B -W error` `test_s159_r5.py` | **`5 tests OK (skipped=1) ×3`** (`0.924s`, `1.158s`, `0.929s`) |
| R5 Unit Suite (`3×` GPU-venv CPU) | `S159_HF_STAGE_DIR=<HF_STAGE>` `test_s159_r5.py` (`torch 2.15.0+cu132`, `safetensors 0.8.0`) | **`5/5 OK ×3`** (`12.516s`, `8.018s`, `6.310s`, `skipped=0`) |
| Override Fail-Closed Probes | `S159_HF_STAGE_DIR=""` & bad path; unset sibling fallback | `RC=1` fail-closed ×2; sibling fallback `5/5 OK` |
| Dual `aletheia mutate` | `default` & `--guards require_ok` (`--max-mutants 0 --timeout 25`, `verify_s159_holosphere_v4_15m_flagship.py`) | **`147/147 = 100.0%` KILLED** (`0` survived, `default`) & **`147/147 = 100.0%` KILLED** (`0` survived, `--guards require_ok`) |
| Whole-File `ast.BoolOp` Sweep | `and <-> or` flip sweep across `verify_s159_holosphere_v4_15m_flagship.py` | **`72/72 = 100.0%` KILLED** (`0` survived) |

---

## 4. Final Verdict

**`PASS`** — Both `Track S159` and `<EXTERNAL_HF_RELEASES_DIR>/holosphere-v4-monarch2-sm86-15m/` pass Delta-5 disjoint external verification (`vibe` `mistral-large-4-0`, `HIGH 0 · MED 0 · LOW 0`), `3× -I` stdlib and `3×` GPU-venv CPU runs (`5/5 OK`), dual `147/147` mutation testing, `72/72` AST `BoolOp` flips, `2/2` `audit-check` passes, and live override fail-closed checks.

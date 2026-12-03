# AUDIT-185R4-GLMFLASH — Track S85 R4 Surgical Delta Verification (Dual-Family Closure)

- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s85-mesh-transformations-unlock/` (8 frozen files)
- **Date (UTC):** `2026-11-25`
- **External Provenance:**
  - **Primary Verbatim English Receipts:** `grok-4.7-build-fast` via xAI Grok CLI `1.0.92` (`--reasoning-effort low`, read-only, zero model/harness identity in prompt) — exact auditor that caught the 32-leaf `SEC`/`FR0` gap in R3!
  - **Secondary Independent Live Run:** `zai-glm-5-3-flash` via Mistral Vibe CLI `3.1.4` (`10` live read-only bash executions confirming `8/8` manifest, `18/18` Lean, `337/337` leaf rejection; replaced with Grok's verbatim English report due to Chinese output formatting)
- **Verdict:** **`VERIFIED`**

---

## Executive Summary

The sole blocking defect from `AUDIT-185R3-GROK47` (`32/337` surviving scalar leaves on `SEC`/`FR0`) is **100.0% CLOSED**. All `5/5` core files remain bit-identical untouched, `REPORT.md §5` parity is `7/7` exact, CLI & live `Lean 4.36.0` (`18/18` `[propext, Quot.sound]`) & 3-mode hermetic R5 (`10/10 OK ×3 -I`) pass, and exhaustive basic + smart `+1 ULP` numeric-preserving single-leaf re-signed tamper sweeping rejects **`337/337` on `SEC`**, **`337/337` on `FR0`**, and **`674/674` on `FR1`** (`0` survivors, `0` crashes, `caller_immutable=True`), while preserving order-independent row-swap `FR0`-pass / `FR1` `FULL_REPLAY_MISMATCH` killability and all prior R2 security gates.

---

## 1. Frozen 8-File Manifest & Core-5 Immutability (`7/7` §5 Parity)

Exact inventory (`8` files, `0` subdirs, `0` `__pycache__`/`.pyc`, cert mode `0600`; `pre == post` SHA-256 `8/8` unchanged):

| File | Status | Mode | Bytes | Lines | SHA-256 |
|---|---|---:|---:|---:|---|
| `MeshTransformationsUnlock.lean` | **UNTOUCHED** | `0644` | 21,131 | 414 | `553a0c63ef82ca696c390cf206d1d20e7ab13ab5b82dc505ce34fc18ca19b8ef` |
| `lakefile.toml` | **UNTOUCHED** | `0644` | 131 | 5 | `7b9465ea2c560f1485f20cc7968c3c553fe4bb3b6259729f5b82a33f0cf6a8d6` |
| `lean-toolchain` | **UNTOUCHED** | `0644` | 25 | 1 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `s85_mesh_transformations_certificate.json` | **UNTOUCHED** | **`0600`** | 11,078 | 1 | `f9a7c7efe7d63c0b9be36041b365d43a1b31ec4c1565e97c962631bde464dd50` |
| `s85_mesh_transformations_oracle.py` | **UNTOUCHED** | `0644` | 42,378 | 1,019 | `972336513e92e7a1fbaeb18193feeeeb63171673a3a47cb10a425395d2c742a7` |
| `verify_s85_mesh_transformations.py` | R4 | `0644` | 63,906 | 1,334 | `7518681b5e690ac9b20b93e2a75e899c6918aaf35403827cb5e5c0012f212ed5` |
| `test_s85_mesh_transformations_r5.py` | R4 | `0644` | 92,764 | 1,497 | `1aa62fd86a09d54fb2a5227449440f637e6752f2700cbe44d50982940434e757` |
| `REPORT.md` | R4 | `0644` | 28,337 | 192 | `94aa83608bd221375f6325789fdef147638a0920f68dbc5cc3bf0215380e681b` |

---

## 2. CLI, Live `Lean 4.36.0`, & 3-Mode R5 Parity

- `--standalone | cmp - s85_mesh_transformations_certificate.json` -> `rc=0` (`STANDALONE_CMP_OK`).
- `--check s85_mesh_transformations_certificate.json` -> `rc=0` (`OK cd54b65fe0c1a1bf8f9286c6cf43c12de747e742790dda929547983982a091d9`).
- `--verify-lean MeshTransformationsUnlock.lean --json` -> `rc=0`, **`theorems_verified=18`**, `Lean 4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), all 18 axiom lists `['propext', 'Quot.sound']` (`verify_s85_mesh_transformations.py:797-832`).
- `test_s85_mesh_transformations_r5.py`: **`10/10 OK ×3`** across `-I -B`, `-I -O -B`, and `-I -B -W error`.

---

## 3. Exhaustive `337`-Leaf Re-Signed Tamper Sweep (Basic + Smart `+1 ULP`)

Executed across `secondary_audit_payload` (`:848`) and `verify_certificate_dict` at `FR0` & `FR1` (`:1168-1210`) with full dual-hash re-signing:
- **`basic_sec_rej/total`: `337/337`**
- **`basic_fr0_rej/total`: `337/337`**
- **`smart_sec_rej/total`: `337/337`** (including all **`93/93`** distinct numeric-preserving `+1 ULP` bumps killed!)
- **`smart_fr0_rej/total`: `337/337`**
- **`fr1_rej/total`: `674/674`**
- **`crashes`: `0`**, **`survivors`: `0`**, **`caller_immutable`: `True`**

---

## 4. Row-Swap & R2 Regression Checks

- `single_surgery_rows[0] <-> [1]` swap (`test_s85_mesh_transformations_r5.py:1392-1400`): `rowswap_fr0_valid=True`, `rowswap_fr1_code=FULL_REPLAY_MISMATCH`.
- `4,301`-digit integer DoS -> typed `INT_TOO_LARGE` (`:650-659`).
- `T4_SY_POS` guard (`:1076-1078`) live and exercised in passing R5 (`test_s85_mesh_transformations_r5.py:1325-1332`); `"0/1"` fails earlier at `NONCANONICAL_RATIONAL`.
- `#2645` / `#2728` `X1` Lean scanner (`:229-247, :714-731`): `_root_.sorryAx` & `decide +native` -> `LEAN4_TRUST_ESCAPE`, frozen `.lean` & all 8 clean controls -> **`FP = 0`**.
- Live 6-var poisoned-env (`LEAN_PATH`, `LEAN_OPTS`, `ELAN_HOME`, `LAKE_HOME`, `LD_PRELOAD`, `LD_LIBRARY_PATH`): `_clean_lean_env` (`:251, :734-736`) leaked `0` keys and live `verify_lean4_file_live` returned **`18/18`** on Lean `4.36.0`.

**Final Verdict: `VERIFIED`.**

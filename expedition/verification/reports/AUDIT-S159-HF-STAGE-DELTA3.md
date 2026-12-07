# External & Deterministic Delta-3 Audit — `Track S159` & External HF Release Stage (`#4102`)

- **Timestamp (UTC):** `2026-11-26T19:36:00Z`
- **Target Workspaces:** `track-s159-holosphere-v4-15m-flagship/` (`8` files) and external HF staging `holosphere-v4-monarch2-sm86-15m/` (`11` files, `19` total)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborators (from Delta-2 `muse-wonder-full-1.0` & `hermes v0.23.4`):
    - `track-s159`: `grok 1.0.92` (`grok-4.7-build-fast`, read-only archive snapshot, `4,747 B`, `RC=0`)
    - `hf_stage`: `claude 2.1.332` (`Read,Grep,Glob`, read-only archive snapshot, `8,686 B`, `RC=0`)
  - Independent Local Deterministic & Live Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`): `3× -I`, `test_s159_r5.py`, `aletheia mutate`, `72`-site whole-file AST `BoolOp` sweep, `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded`, CPU Torch `run_e2e_inference.py`, and direct FIFO/symlink/UTF-8/`PYTHONINTMAXSTRDIGITS=0`/depth-65/tamper live repros
- **Overall Verdict:** **`NEEDS-FIX`** (`HIGH 0 · MED 3`, all live-reproduced/verified under Law-3/Law-4 threat-model boundary)

---

## 1. Audited Artifact SHA-256 Manifest (`19` Files)

| Surface | File | SHA-256 |
|---|---|---|
| `track_s159` | `PREREG_S159.md` | `6e14ec9c783cffc422cbe785b137ff75e10fea75fa81956b0318e13ce47accde` |
| `track_s159` | `REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md` | `121525a87e7bc548141ea4a0138a7c96e3093122932e51c6f1276adf75a29f2b` |
| `track_s159` | `ptxas_s159_zero_spill_receipt.json` | `6381f331c606585e89c8068c08bd87b30b88550691150f109bc81c32cde9c011` |
| `track_s159` | `run_s159_flagship_v4_train_and_export.py` | `d2f7028a677d10adb27fbd4ccc0c2863a0e1fddf19d4b10add654f0fda93b470` |
| `track_s159` | `s159_holosphere_v4_15m_flagship_results.json` | `2323d3734e2c6da7467e3629476c32b31a7abec8f3a3cac1c84e1b5aa71f565c` |
| `track_s159` | `s159_monarch2_head_launcher_sm86.cu` | `c31ec24de0522c4bac4162732cd2d689acd22ab4a71bdf67a1412ad1b9df5464` |
| `track_s159` | `test_s159_r5.py` | `396206f333ae499338b4ac261c91b85d870df8136fbd900124e10dd5d11d4e77` |
| `track_s159` | `verify_s159_holosphere_v4_15m_flagship.py` | `dfd95906a470d43293d3894540f82e43562ecc7827c314151a482c00f17f1191` |
| `hf_stage` | `README.md` | `4b22a745085c8e756470932fcdf9197d74cd09d62ef04bbcdd2438f94de77537` |
| `hf_stage` | `config.json` | `3dcd938395dbd7083a9aecd7d9745cff813d8e8ce618fd88870bd74d450fc741` |
| `hf_stage` | `model.safetensors` | `aaf36f6772d39a3527055fe66170181cb3826c44246be787d04e23c34b8783d3` |
| `hf_stage` | `modeling_holosphere_v4.py` | `0248fe63e1089d2ad1f6135a0ed6dd756e3196885f1a28eb5a3bbd7471a3272a` |
| `hf_stage` | `run_e2e_inference.py` | `f8b977b5ce71282911638818dff44d945258f9b80d763dc5746b574fc1c0a50a` |
| `hf_stage` | `verification_receipt.json` | `b59eac61f618271963eaaeaa8f36b01748f482dce2a4d4b9d4cb5edbdd296a15` |
| `hf_stage` | `kernels/holosphere_v3_infer_sm86.cu` | `e491702054a05bad01727ad1378a1eb88419c16d638b11a34f69d2c8d0b5f66e` |
| `hf_stage` | `kernels/holosphere_v4_monarch2_e2e_sm86.cu` | `cfde5389e00048a06a5e551c970d442a80b92ff8a255ad91e98e1ead85abd54c` |
| `hf_stage` | `kernels/holosphere_v4_monarch2_head_launcher_sm86.cu` | `c31ec24de0522c4bac4162732cd2d689acd22ab4a71bdf67a1412ad1b9df5464` |
| `hf_stage` | `kernels/ptxas_v4_head_zero_spill_receipt.json` | `fe87eb307cb9adc91b86099138639e5e489ccb6d2d44cf9c5c287772267d70b2` |
| `hf_stage` | `kernels/razor_abi_4byte_sys.h` | `b6e30ae8cf53983d4cfcc7979234ba9da2e3522b1252c88ca7a0d2f86dccfd3c` |

---

## 2. Deterministic & Live Verification Baseline (`PASS`)

| Check | Result | Evidence |
|---|---|---|
| `aletheia audit-check` (`--strict-ancestors --safety-scan --strict-unseeded`) | **`PASS`** | `status: PASS`, `passed: True` |
| `3× -I` `verify_s159_holosphere_v4_15m_flagship.py --check --require-verdict CONFIRMED --json` | **`PASS`** | Bit-identical stdout SHA-256 `f6a9c3c2554e73ee72cb41471064255bd394603978c05f1e8125187f551ee095` across `-I -B`, `-I -O -B`, `-I -B -W error` |
| `python3 -I -B test_s159_r5.py` | **`PASS`** | `Ran 5 tests in 4.459s -> OK` |
| `aletheia mutate` (`147` mutants) & whole-file AST `BoolOp` | **`PASS`** | `147/147 = 100.0%` KILLED (`0` survived); `72/72 = 100.0%` `BoolOp` KILLED (`0` survived) |
| CPU Torch E2E (`run_e2e_inference.py --verify --weft-rollback-demo --backend pytorch`) | **`PASS`** | `0 / 936,960` `[16, 11, 4]` syndromes, `smoke_logits_shape: [1, 6, 256]`, `receipt_sha256_match: true`, `weft_rollback_demo.passed: true`, `0.0` drift |
| Prior Hardening Probes Closed (live-verified) | **`CLOSED`** | Track S159: `FIFO` (`NOT_REGULAR_FILE`), ancestor symlink (`SYMLINK_FORBIDDEN`), `4400`-digit under `PYTHONINTMAXSTRDIGITS=0` (`INT_DIGIT_LIMIT`), bad UTF-8 (`READ_OR_PARSE_ERROR`), valid-syntax depth `65` (`JSON_DEPTH_LIMIT`). HF Stage: `HF_FIFO` (`NON_REGULAR_FILE`), `HF_ANC_SYM` (`SYMLINK_ANCESTOR_FORBIDDEN`), `HF_BAD_UTF8` (`JSON_PARSE_ERROR`), `HF_4400D` (`JSON_INT_DIGIT_LIMIT`), `HF_DEPTH65_VALID` (`JSON_DEPTH_LIMIT`), tampered `config.json` (`CONFIG_SHA256_MISMATCH`), hub-cache symlink outside `blobs/` (`SYMLINK_OUTSIDE_HF_HUB_BLOBS`) |

---

## 3. Confirmed Blocking Findings (`HIGH 0 · MED 3`)

### MED-1 (`hf_stage/modeling_holosphere_v4.py:667-680` vs `hf_stage/README.md:63`): Optional Kernel Receipt Check Skips Hash Binding When Deleted
- **Detail:** `HoloSphereV4ForCausalLM.from_pretrained(..., verify_receipt=True)` checks `kernels/ptxas_v4_head_zero_spill_receipt.json` inside `if ptx_path.exists() or ptx_path.is_symlink():`. If that kernel receipt file is deleted from a staged bundle, `from_pretrained(..., verify_receipt=True)` skips `ptxas_v4_head_receipt_sha256` verification completely while returning `_verified_receipt = True`, contradicting `hf_stage/README.md:63` (`"verifies ... kernels/ptxas_v4_head_zero_spill_receipt.json SHA-256 digests"`). It also does not verify the kernel receipt's own `schema` or `energy_power_status`.
- **Live Reproduction:** Copying `hf_stage/` to a temp directory and deleting `kernels/ptxas_v4_head_zero_spill_receipt.json` loaded without error (`HF_MED1_MISSING_PTXAS_RECEIPT_LOADED: True aaf36f6772d3`).
- **Required Fix:** When `verify_receipt=True` (and/or `ptxas_v4_head_receipt_sha256` is present in `verification_receipt.json`), require `kernels/ptxas_v4_head_zero_spill_receipt.json` unconditionally (fail closed if missing) and verify its `schema` and `energy_power_status`.

### MED-2 (`hf_stage/README.md:22` vs `:40, :58`): Self-Contradictory Telemetry Disclaimer
- **Detail:** `hf_stage/README.md:22` states `"energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED — zero uncontrolled laptop telemetry claims are published."` Yet `:40` publishes uncontrolled-laptop decode latencies (`536.720 us/tok`, `466.020 us/tok`), contradicting the unqualified `"zero uncontrolled laptop telemetry claims"` wording.
- **Required Fix:** Narrow `:22` to energy/power telemetry claims (e.g., `"zero uncontrolled laptop energy or power telemetry claims are published; runtime latencies below are uncontrolled-laptop operational observations"`), aligning with `:58` and `REPORT_S159:80`.

### MED-3 (`track_s159/REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md:78, :89, :91-95`): Stale Policy-Vector/Mutant Counts & Wrong 4 d.p. Roundings
- **Detail:**
  1. `:89` claims `91/91` bad and `52/52` good policy vectors, whereas live `verify_s159_holosphere_v4_15m_flagship.py:16` and `test_s159_r5.py:159-195` run **`93/93` bad and `53/53` good**.
  2. `:91-95` report `140/140` `aletheia mutate` mutants and `68/68 BoolOp` flips, stale relative to Delta-3's live **`147/147`** mutants and **`72/72 BoolOp`** sites.
  3. `:78` writes `"+0.1349 BPB exact (+0.1350 at 4dp, T=2048)"` and `"+0.1581 BPB exact (+0.1580 at 4dp, T=8192)"`. Live exact rationals from `s159_holosphere_v4_15m_flagship_results.json` are `29969691353/222131750000 = 0.1349185...` (**`+0.1349`** at 4 d.p.) and `42871423033/271186500000 = 0.1580883...` (**`+0.1581`** at 4 d.p.).
- **Required Fix:** Update `REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md:78, :89, :91-95` to exact live values (`93/93` & `53/53`, `147/147` & `72/72`, `+0.1349` & `+0.1581`).

---

## 4. Non-Blocking Observations (`LOW`)

1. **`hf_stage/modeling_holosphere_v4.py:562-574, :682-686` & `run_e2e_inference.py:175`:** Unwrapped `SafetensorError`, `load_state_dict RuntimeError`, malformed-config `KeyError`/`TypeError`/`OverflowError` (floats in `config.json`), or symlink-swap `OSError` fail closed cleanly with `RC=1` traceback rather than `HoloSphereV4ModelError` `RC=2`.
2. **`hf_stage/modeling_holosphere_v4.py:63-65, :83-84, :101` vs `README.md:75`:** Under `--allow-hf-hub-cache-symlinks`, subdirectory symlinks inside a snapshot root are allowed if final resolved targets reside inside `blobs/`.
3. **`hf_stage/modeling_holosphere_v4.py:255` & `kernels/holosphere_v3_infer_sm86.cu:238`:** Empty `byte_ids` hits `IndexError` (`run_e2e_inference.py` rejects empty prompts cleanly at `:111`); `.cu` reference masks token IDs rather than bounds-checking (disclosed at `README.md:57`).

---

## 5. Verdict Summary

**`NEEDS-FIX`** — Delta-3 closes all prior hardening & JSON/symlink/UTF-8/`PYTHONINTMAXSTRDIGITS=0` issues cleanly (`0` mutant survivors out of `147` + `72/72 BoolOp`, CPU E2E `0.0` drift), leaving `3` concrete `MED` fixes (`modeling_holosphere_v4.py:667-680` optional kernel receipt deletion bypass + `hf_stage/README.md:22` contradictory telemetry line + `REPORT_S159:78,:89,:91-95` stale vector/mutant counts & 4dp typo).

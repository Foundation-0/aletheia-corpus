# External & Deterministic Delta-4 Audit — `Track S159` & External HF Release Stage (`#4133`)

- **Timestamp (UTC):** `2026-11-26T20:10:00Z`
- **Target Workspaces:** `track-s159-holosphere-v4-15m-flagship/` (`8` files) and external HF staging `holosphere-v4-monarch2-sm86-15m/` (`11` files, `19` total)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborators (from Delta-3 `grok 1.0.92` on `track_s159` & `claude 2.1.332` on `hf_stage`):
    - `hf_stage`: `hermes v0.23.4` (`-t file --ignore-rules`, read-only archive snapshot, `11,983 B` raw log / `68` L `Verdict: PASS`, `HIGH 0 · MED 0 · NONE`)
    - `track_s159`: `claude 2.1.332` (`Read,Grep,Glob`, read-only archive snapshot, `5,098 B`, `RC=0`, `Verdict: NEEDS-FIX`, `MED-A` + `LOW-B`/`LOW-C`)
  - Independent Local Deterministic & Live Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`): `aletheia audit-check`, `3× -I` parity, `test_s159_r5.py` (default Python + GPU-venv Python + isolated snapshot without sibling HF dir), `147/147` dual `aletheia mutate`, `72/72` `BoolOp`, CPU Torch `run_e2e_inference.py`, and live MED-1 deleted `ptxas_v4_head_zero_spill_receipt.json` probes
- **Overall Verdict:** **`NEEDS-FIX`** (`HIGH 0 · MED 1 · LOW 2`, `MED-1` live-reproduced)

---

## 1. Audited Artifact SHA-256 Manifest (`19` Files, Local == Archive)

| Surface | File | SHA-256 |
|---|---|---|
| `track_s159` | `PREREG_S159.md` | `6e14ec9c783cffc422cbe785b137ff75e10fea75fa81956b0318e13ce47accde` |
| `track_s159` | `REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md` | `23651d4da0060fb916f2209c8718f979dc971dcdf8b7a5b8c63b1a367c0e4646` |
| `track_s159` | `ptxas_s159_zero_spill_receipt.json` | `6381f331c606585e89c8068c08bd87b30b88550691150f109bc81c32cde9c011` |
| `track_s159` | `run_s159_flagship_v4_train_and_export.py` | `d2f7028a677d10adb27fbd4ccc0c2863a0e1fddf19d4b10add654f0fda93b470` |
| `track_s159` | `s159_holosphere_v4_15m_flagship_results.json` | `2323d3734e2c6da7467e3629476c32b31a7abec8f3a3cac1c84e1b5aa71f565c` |
| `track_s159` | `s159_monarch2_head_launcher_sm86.cu` | `c31ec24de0522c4bac4162732cd2d689acd22ab4a71bdf67a1412ad1b9df5464` |
| `track_s159` | `test_s159_r5.py` | `88ac26637c83a636e0a0f3f68a129e1322837a74ae8ecf10c6f0f6cb53bf8ca5` |
| `track_s159` | `verify_s159_holosphere_v4_15m_flagship.py` | `dfd95906a470d43293d3894540f82e43562ecc7827c314151a482c00f17f1191` |
| `hf_stage` | `README.md` | `f7d781aec3315376087c8be364ea0237d03045da1cc27bd8809501e58e011c21` |
| `hf_stage` | `config.json` | `3dcd938395dbd7083a9aecd7d9745cff813d8e8ce618fd88870bd74d450fc741` |
| `hf_stage` | `model.safetensors` | `aaf36f6772d39a3527055fe66170181cb3826c44246be787d04e23c34b8783d3` |
| `hf_stage` | `modeling_holosphere_v4.py` | `c534325c2a38ea26e2e13e9523529ed16776bf67621aa83d64e3887cf7a9d475` |
| `hf_stage` | `run_e2e_inference.py` | `f8b977b5ce71282911638818dff44d945258f9b80d763dc5746b574fc1c0a50a` |
| `hf_stage` | `verification_receipt.json` | `b59eac61f618271963eaaeaa8f36b01748f482dce2a4d4b9d4cb5edbdd296a15` |
| `hf_stage` | `kernels/holosphere_v3_infer_sm86.cu` | `e491702054a05bad01727ad1378a1eb88419c16d638b11a34f69d2c8d0b5f66e` |
| `hf_stage` | `kernels/holosphere_v4_monarch2_e2e_sm86.cu` | `cfde5389e00048a06a5e551c970d442a80b92ff8a255ad91e98e1ead85abd54c` |
| `hf_stage` | `kernels/holosphere_v4_monarch2_head_launcher_sm86.cu` | `c31ec24de0522c4bac4162732cd2d689acd22ab4a71bdf67a1412ad1b9df5464` |
| `hf_stage` | `kernels/ptxas_v4_head_zero_spill_receipt.json` | `fe87eb307cb9adc91b86099138639e5e489ccb6d2d44cf9c5c287772267d70b2` |
| `hf_stage` | `kernels/razor_abi_4byte_sys.h` | `b6e30ae8cf53983d4cfcc7979234ba9da2e3522b1252c88ca7a0d2f86dccfd3c` |

---

## 2. Deterministic, Mutation, & HF E2E Verification Matrix (`PASS`)

| Gate | Scope / Command | Observed Result |
|---|---|---|
| `aletheia audit-check` | `--strict-ancestors --safety-scan --strict-unseeded --scripts verify_s159_holosphere_v4_15m_flagship.py` | **`PASS`** (`passed: True`) |
| `3× -I` Verifier & R5 | `python3 {-I -B, -I -O -B, -I -B -W error}` | Bit-identical stdout SHA-256 `f6a9c3c2554e73ee72cb41471064255bd394603978c05f1e8125187f551ee095` ×3; `test_s159_r5.py` **`5/5 OK ×3`** (`3.365s`, `3.437s`, `4.270s`) & GPU-venv CPU **`5/5 OK`** (`7.784s`) |
| Dual `aletheia mutate` | `mutate verify_s159_holosphere_v4_15m_flagship.py --max-mutants 0 --timeout 25 --workers 4` (`default` & `--guards require_ok`) | **`147/147 = 100.0%` KILLED** (`default`) & **`147/147 = 100.0%` KILLED** (`require_ok`), `0` survived, `null_mutant=passed`, `truncated=False` |
| Whole-File AST `BoolOp` | Direct `and <-> or` sweep on `verify_s159_holosphere_v4_15m_flagship.py` | **`72/72 = 100.0%` KILLED** (`0` survived) |
| CPU E2E + Live MED-1 Delete | `run_e2e_inference.py --verify --weft-rollback-demo --backend pytorch` + deleting `kernels/ptxas_v4_head_zero_spill_receipt.json` on temp HF copy | E2E **`passed=true`**, `receipt_sha256_match=true`, `0` syndromes, `0.0` drift; deleted `ptxas` receipt exits **`RC=2 MISSING_FILE`** & raises `HoloSphereV4ModelError MISSING_FILE` (Prior **MED-1, MED-2, MED-3 CLOSED**) |

---

## 3. Finding Blocking Ship (`0 HIGH · 1 MED · 2 LOW`)

1. **[MED-1] `track_s159/test_s159_r5.py:612-620,:658` silently skips the entire HF MED-1 regression suite when `hf-releases` or `torch`/`safetensors` are unavailable (zero `skipped` count reported):**
   - `:612-620` discovers the HF stage only by scanning ancestors for `hf-releases/holosphere-v4-monarch2-sm86-15m/modeling_holosphere_v4.py` and guards `:621-752` under `if hf_stage_dir is not None:` with no `else: self.skipTest(...)` or failure.
   - `:658` guards runtime/CLI checks (`:659-752`) under `if importlib.util.find_spec("torch") is not None and importlib.util.find_spec("safetensors") is not None:` with no `else: self.skipTest(...)`.
   - **Live Repros:** (a) Running `python3 -I -B test_s159_r5.py` inside the standalone archive `/dev/shm/cr_s159_d4/track_s159` (without sibling `hf-releases/`) silently skipped all of `:621-752` and printed `Ran 5 tests in 2.759s — OK` (`0` skipped). (b) Running `python3 -B test_s159_r5.py` inside `track-s159-holosphere-v4-15m-flagship/` under default `/usr/bin/python3` (`PY_I_TORCH: None`, `PY_B_TORCH: None`) silently skipped all PyTorch runtime/CLI MED-1 tests (`:659-752`) and printed `Ran 5 tests in 2.677s — OK` (`0` skipped), contrary to `REPORT_S159:89` (`5/5 OK ×3 ... fail-closed missing/tampered ptxas receipt regression checks`).
   - **Fix:** Add an explicit path override (e.g., environment variable — fail if set and invalid; call `self.skipTest(...)` when unset) AND call `self.skipTest(...)` (or run pure-stdlib AST/source checks unconditionally + report `skipped=1` explicitly when `torch`/`safetensors` are absent) instead of silent `if ...:` no-op passes; refresh `test_s159_r5.py` SHA in `REPORT_S159` once updated.

- **Non-Blocking Low Observations (`2 LOW` from `claude 2.1.332`):**
  1. `test_s159_r5.py:644-651` checks `PTXAS_RECEIPT_SELF_HASH_MISMATCH` and `PTXAS_RECEIPT_BINDING_MISMATCH` only via substring membership in `mod_src`; add live runtime tests corrupting `ptxas` bytes (self-hash) and re-signing without updating the parent pin (binding mismatch).
  2. `hf_stage/modeling_holosphere_v4.py:685-692` binds `ptxas_v4_head_zero_spill_receipt.json` SHA-256 and self-hash without re-hashing `kernels/*.cu` directly against `cu_sha256` (`from_pretrained` is pure-PyTorch inference and does not compile/launch `.cu`).

---

## 4. Verdict

**`NEEDS-FIX`** — Prior Delta-3 defects (`MED-1` unconditional HF `ptxas` receipt enforcement, `MED-2` README telemetry scoping, and `MED-3` `REPORT_S159` metrics/rounding/vectors) are **100% CLOSED** (`hf_stage` `hermes v0.23.4` = `PASS`, `147/147` dual mutate, `72/72 BoolOp`, live deleted-`ptxas` `RC=2`), with **1 remaining `MED-1`** where `test_s159_r5.py:612-620,:658` silently passes `5/5 OK` without reporting skipped coverage when `hf_stage` or `torch`/`safetensors` are absent.

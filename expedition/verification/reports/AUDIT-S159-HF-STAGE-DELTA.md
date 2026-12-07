# External & Deterministic Release Delta Audit — `AUDIT-S159-HF-STAGE-DELTA`

- **Audit ID / Queue Item:** `AUDIT-S159-HF-STAGE-DELTA` (`#4012`)
- **Targets:**
  - `track-s159-holosphere-v4-15m-flagship/` (`8` files; `WEIGHTS = 0`)
  - `<EXTERNAL_HF_RELEASES_DIR>/holosphere-v4-monarch2-sm86-15m/` (`11` files incl. `8,904,848 B` `model.safetensors` & `5` `kernels/` files)
- **Timestamp (UTC):** `2026-11-26T17:50:00Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Cross-family dual read-only external review via **`muse 1.4.25` (`muse-wonder-full-1.0`, `--reasoning-effort high`)** on the HF staging bundle (`NEEDS-FIX`: `3` HIGH, `6` MED, `5` LOW) AND **`claude 2.1.332` (`--strict-mcp-config --tools ""`)** on Track `S159` + HF bundle (`NEEDS-FIX`: `3` HIGH domain + `4` MED), independently confirmed via direct execution (`Torch 2.15.0+cu132` CPU E2E + pure-Python `0..259` collision test, `nvcc -O3 -arch=sm_86 --Werror all-warnings --ptxas-options=-v`, `aletheia audit-check ×2`, `3× -I`, `test_s159_r5.py`, `129/129 ×2` `aletheia mutate`, `64/64` AST `BoolOp`, and symlink/tamper/AST/energy probes).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifests (`19 / 19` SHA-256 Digests Matched)

### 1.1 `track-s159-holosphere-v4-15m-flagship/` (`8` Files, `WEIGHTS = 0`)

| File | SHA-256 |
|---|---|
| `PREREG_S159.md` | `6e14ec9c783cffc422cbe785b137ff75e10fea75fa81956b0318e13ce47accde` |
| `REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md` | `9af306c77e143dae109616cdcfb2c9d1c089cea546cdc0e9f364b30913c017b1` |
| `s159_monarch2_head_launcher_sm86.cu` | `c31ec24de0522c4bac4162732cd2d689acd22ab4a71bdf67a1412ad1b9df5464` |
| `ptxas_s159_zero_spill_receipt.json` | `6381f331c606585e89c8068c08bd87b30b88550691150f109bc81c32cde9c011` |
| `run_s159_flagship_v4_train_and_export.py` | `d2f7028a677d10adb27fbd4ccc0c2863a0e1fddf19d4b10add654f0fda93b470` |
| `s159_holosphere_v4_15m_flagship_results.json` | `0d576d65c480d85dd440ddbc47e79d9ef18ff9d3909d5c84238b9c991206fd31` |
| `verify_s159_holosphere_v4_15m_flagship.py` | `36546c31aef218c518784ec7b81abf941ee6e1435d774d56202218054a82db09` |
| `test_s159_r5.py` | `5fcf305f650687fd21d3e33e9f37f06e4a649451ee4d2bb85c996b24c1781c07` |

### 1.2 External Staging `holosphere-v4-monarch2-sm86-15m/` (`11` Files)

| File | SHA-256 |
|---|---|
| `config.json` | `d37a1c9e1959e26467e3fa0e1d877f2bafdf11c1ee32ed42a927e43fb5cd826a` |
| `modeling_holosphere_v4.py` | `b7c88646999325aba6981ca5edcf4e7db55e683b84c1b5e845e3b402c722f239` |
| `model.safetensors` | `aaf36f6772d39a3527055fe66170181cb3826c44246be787d04e23c34b8783d3` |
| `README.md` | `1cf110b9b79a4a32ef5fd80452fc5c8be67122cd0152efbac847ef2903b49f0f` |
| `run_e2e_inference.py` | `f113bc1bd1b702ea33caa39ad7d763720e9ebde912992c3d78f16921f1199bf5` |
| `verification_receipt.json` | `4d568d4764856d70357e678bc861c4823ac164585cbb5a4a3e34f59eddd0e99a` |
| `kernels/holosphere_v3_infer_sm86.cu` | `e491702054a05bad01727ad1378a1eb88419c16d638b11a34f69d2c8d0b5f66e` |
| `kernels/holosphere_v4_monarch2_e2e_sm86.cu` | `579a3ec186f655f918eabba3b3b9dc0e1ca9660a19b6836c6d57b90565e35b79` |
| `kernels/holosphere_v4_monarch2_head_launcher_sm86.cu` | `c31ec24de0522c4bac4162732cd2d689acd22ab4a71bdf67a1412ad1b9df5464` |
| `kernels/ptxas_v4_head_zero_spill_receipt.json` | `fe87eb307cb9adc91b86099138639e5e489ccb6d2d44cf9c5c287772267d70b2` |
| `kernels/razor_abi_4byte_sys.h` | `b6e30ae8cf53983d4cfcc7979234ba9da2e3522b1252c88ca7a0d2f86dccfd3c` |

---

## 2. Verified Delta Improvements & Green Gates

- **Leaks & SPDX:** Dual `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded --scripts verify_s159_holosphere_v4_15m_flagship.py test_s159_r5.py` passed `2/2` (`leak_count = 0`, `safety_findings_count = 0`, `r4_scripts_passed = 2`, `bare_assert_count = 0`, `symlink_count = 0`); HF staging carries `0` owner home-directory paths or handle leaks (`only Apache-2.0 SPDX headers and device decorators`) and SPDX `Apache-2.0` on all 6 code files.
- **Deterministic Parity & Mutation (`Track S159`):**
  - `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check --require-verdict CONFIRMED --json`: bit-identical `6f95be3132ec7dcae27470708375f50d3be9aeb3ae725ab6004f1a7175248b9d`.
  - `test_s159_r5.py`: `Ran 5 tests in 2.244s — OK`.
  - `aletheia mutate` (both default & `--guards require_ok`): **`129 / 129` killed** (`0` survived, `truncated = false`).
  - Whole-file AST `BoolOp` sweep: **`64 / 64` killed** (`0` survived).
- **CUDA `nvcc` & CPU E2E (`HF`):** Cold `nvcc -O3 -std=c++17 -arch=sm_86 --Werror all-warnings --ptxas-options=-v` exited `RC=0` (`27` regs, `1` barrier, `20,480 B` SMEM, `0 B` stack/spills); CPU `run_e2e_inference.py --verify --weft-rollback-demo --generate --prompt "def cayley_su2(omega):" --max-new-bytes 16 --backend pytorch` exited `RC=0` (`54` layers, `936,960` blocks, `0` syndromes, `receipt_sha256_match: true`, `post_rollback_logit_max_abs_drift: 0.0`); tamper probes rejected symlinked `--model-dir` (`RC=2`), symlinked `model.safetensors` (`RC=2`), and tampered receipt under standalone `--generate` (`RC=2`), while Hub-style symlinked entrypoint (`run_e2e_inference.py`) succeeded (`RC=0`).

---

## 3. Blocking Findings (Cross-Family External Audits + Live Verification)

### Finding 1 (HIGH — Mathematical Collision): `input_vocab_size = 260` Is False (`256..259` Bit-Identical to Bytes `33, 32, 35, 34`)
- **Locations:** `HF/modeling_holosphere_v4.py:32, :135-145, :510-529`; `HF/kernels/holosphere_v3_infer_sm86.cu:247-253`; `HF/config.json:17`; `HF/README.md:20, :24, :54`
- **Live Reproduction (`h256_bent4_inject_zero_vram(torch.arange(260), 512)`):** Because `db = d_idx ^ ((lane & 7) << 5)` makes `(db & 33)` parity equal to `(d_idx >> 5) & 1`, `sp_flip = special_tag & ((d_idx >> 5) & 1)` produces **EXACT collisions across all `512` coordinates**:
  - `256` (`BOS`) is **bit-identical** to `33` (`'!'`)
  - `257` is **bit-identical** to `32` (`' '`)
  - `258` is **bit-identical** to `35` (`'#'`)
  - `259` is **bit-identical** to `34` (`'"'`)
  Additionally, `forward()` (`:510`) performs no bounds check (`ids >= 260`, e.g., `512` aliases `0`, `768` aliases `256`).

### Finding 2 (HIGH — Kernel/API Mismatch): V4 E2E CUDA Kernel Accepts Only `uint8_t` Bytes (`0..255`), Omitting `BOS = 256`
- **Locations:** `HF/kernels/holosphere_v4_monarch2_e2e_sm86.cu:92-98, :335, :389`; `HF/run_e2e_inference.py:175`
- **Details:** `holosphere_v4_e2e_impl` takes `const uint8_t* byte_in` and `h256_bent4_byte_inject_s8(uint8_t utf8_byte, ...)` without `special_tag` / `sp_flip` or `int32_t` token IDs, so ids `256..259` (incl. `BOS = 256`) are unrepresentable in the V4 E2E kernel. Also `run_e2e_inference.py:175` with `--backend sm86` silently falls back to CPU PyTorch and never loads or executes any kernel from `kernels/`.

### Finding 3 (HIGH — Hub Deployment Contradiction & TOCTOU): Symlink Refusal Breaks Standard Hugging Face Hub Snapshot Caches + `from_pretrained` Has Zero Hash Verification
- **Locations:** `HF/run_e2e_inference.py:26-27, :51-55, :84-98, :173-176`; `HF/modeling_holosphere_v4.py:60-76, :479-484`
- **Details:**
  1. `huggingface_hub` `snapshot_download` / `hf_hub_download` stores all files in `snapshots/<rev>/` (`config.json`, `model.safetensors`, `verification_receipt.json`, `run_e2e_inference.py`) as symlinks to `../../blobs/<sha>`. While `:27` handles symlinked `run_e2e_inference.py`, `_open_regular_nofollow` rejects symlinked sibling JSON/weight files with `SYMLINK_FORBIDDEN`, breaking standard HF Hub cache usage unless users pass `--local-dir` (undocumented in `HF/README.md`) or symlinks resolving cleanly within the snapshot's `blobs/` directory are supported.
  2. `_verify_release_receipt_and_hashes` (`:85-98`) reads & hashes files and closes handles before `HoloSphereV4ForCausalLM.from_pretrained` (`:176`, `:479-484`) reopens them by pathname (TOCTOU, and `from_pretrained` itself runs zero SHA-256 verification), `json.loads` (`:88`) allows duplicate keys/`NaN` and never asserts `schema`, `verdict == "CONFIRMED"`, `energy_power_status`, or `ptxas_v4_head_receipt_sha256`.

### Finding 4 (HIGH — `Track S159` Verifier Gaps): Energy Regex Misses `'100 W/ token'`, AST Guard Allows `__getattribute__`/`from _operator import`, & TOCTOU
- **Locations:** `track-s159-holosphere-v4-15m-flagship/verify_s159_holosphere_v4_15m_flagship.py:165-178, :207, :215, :267-285, :308-389`
- **Live Reproductions & Details (`task-14942.log` + `claude 2.1.332`):**
  1. **`'100 W/ token'` -> `False`:** Lookahead `(?!/\s|...)` at `:207` skips `'100 w/ '` while `:215` only checks `w/tok(?:en)?s?` without spaces after `/`.
  2. **AST bypasses:** `verify_pure_q_ast` returns **`ALLOWED`** on `(1).__getattribute__('__truediv__')(2)` (`task-14942.log:150`) and `(1).real` (`:151`), omits `format()` / `"%f" % x` / `divmod`, permits `from _operator import truediv` / `from sys import modules` (`:342-349` only checks `fractions`), permits `time`/`random`/`json.loads("1.5")`, and ignores non-`Name` `Fraction` shadowing (`def f(Fraction):`, `class Fraction:`, `import x as Fraction`).
  3. **JSON/File Loader:** `load_strict_canonical_json` (`:268-278`) and `sha256_file` (`:386-395`) perform `is_symlink()`/`is_file()`/`open()` without `O_NOFOLLOW` TOCTOU safety, and `:273` omits `parse_float`.

### Finding 5 (MED — Receipt/README Completeness & PyTorch Buffer Semantics)
- **Locations:** `HF/README.md:24-26, :30, :37-38, :53, :55`; `HF/modeling_holosphere_v4.py:458, :487`
- **Details:** While numeric BPB/latency/logit values in `HF/README.md` match `HF/verification_receipt.json` and `s159_holosphere_v4_15m_flagship_results.json` (confirming `+0.1197 / +0.1349 / +0.1581` against `Row3` rationals), `HF/README.md:30` says `"All metrics below match verification_receipt.json ... verbatim"`, whereas `t_0=32`, `"all 6 layers"`, `15,110,144` params, and `Row0`/`Row3` baseline rationals do not appear inside `HF/verification_receipt.json`. Additionally `modeling_holosphere_v4.py:458` registers `256x256` FP32 `h256_mat`/`fwht_mat` buffers (`~512 KiB` runtime GPU memory on PyTorch path, so clarify `"0 B stored parameter tables"` vs runtime buffers).

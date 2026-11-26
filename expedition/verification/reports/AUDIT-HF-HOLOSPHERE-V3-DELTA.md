# Hugging Face Staged Flagship Bundle Delta Sign-Off (`AUDIT-HF-HOLOSPHERE-V3-DELTA`)

- **Date:** `2026-11-26`
- **Target Bundle:** `hf-releases/holosphere-v3-unified-sm86-15m/` (`ahrazzle/holosphere-v3-unified-sm86-15m`, `14` files, `0` uploads, `14/14 PRE == POST SHA-256 OK`, `0` `__pycache__`)
- **Router Protocol:** `SOP-11` (`ZERO` model/vendor/tier/CLI identity in delegated prompt; CPU-only `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `--dry-run` only, `0` mutations)
- **Final Verdict:** **`NEEDS_FIX` (Technical `F1`–`F6` Fixes ALL `PASS`; Hold ONLY for 1-Line `README.md:26` Live-GitHub Sync After `Moissanite-Labs/silisense#2` Merged Live at `06:28:02Z` `@ d621fd00`)**

---

## 1. Provenance & Cohort

| Slot | Model / CLI Harness | Raw Result | Verdict |
|---|---|---|---|
| External Forensic Delta Verifier | `claude 2.1.332` (`--max-turns 8 --effort medium`) | `3,839 B`, `RC=0` | **`NEEDS_FIX`** (single live-status mismatch `README.md:26` `silisense#2` `OPEN` vs newly merged `d621fd00`; `F1`–`F6` all other checks `PASS`) |
| Direct Local Verification | Python `-I -B` + `run_e2e_inference.py` + `publish_hf_artifact.sh --dry-run` + `gh pr view` | All `RC=0`, `14/14 OK` | Confirmed `5/5` SPDX, `8/8` `bundled_kernels`, canonical self-hash `5f32a12c...`, `0` drift, `--dry-run PASS`, live `silisense#2` `MERGED d621fd00` |

---

## 2. Updated Bundle Checksums (`14/14 PRE == POST SHA-256 OK`, `0` `__pycache__`)

- **Immutable Weights & Runtime (Unchanged):**
  - `model.safetensors`: `aebf0f8f3465ab5e20e0370eabbb9e2e65da2a6bcdc36b54fbd1b3d3744d9323` (`8,963,044 B`, `0 / 945,280` Extended Hamming `[16,11,4]` errors across `55` layers)
  - `config.json`: `9a76a7ab10b74fb166da9067ba284255801b5bf850522a0cd6615d1ae0323104`
  - `modeling_holosphere_v3.py`: `9eb3fb2303d210e09ba1371039c3a1fc4795ba9b47ea2d4302b68d3959b63dc7`
  - `run_e2e_inference.py`: `d03f2931a9800aab1fe2cda781aca04b4d8fb51cfa0df7517a0d4ede2e3bdfdc`
  - `kernels/razor_abi_4byte_sys.h`: `b6e30ae8cf53983d4cfcc7979234ba9da2e3522b1252c88ca7a0d2f86dccfd3c`
- **Updated Card, SPDX Kernels, PTXAS Receipts & Self-Hashed Verification Receipt:**
  - `README.md`: `2a47c87d1dfaba1ac5609162b8bdce84c3b7151d88fe550521041b5ef64c0751`
  - `kernels/holosphere_h256_chunk32_sm86.cu`: `9b24921537e36c61205209bf74bb9037ed9d6106764a963267fae66e88b4e68c` (`84,463 B`, line 1 `// SPDX-License-Identifier: Apache-2.0`)
  - `kernels/holosphere_v3_ext.cu`: `2d4bf4c449ed86048115f29dc5c10235dbaffaa44a1f2c2fb26d17c8ce84c3ec` (`32,456 B`, line 1 `// SPDX-License-Identifier: Apache-2.0`)
  - `kernels/holosphere_v3_frontier_sm86.cu`: `e11e9d7ad0dfe38ad820a16f6ddab8d0473d6819146b5571d16cc61eac374548` (`40,131 B`, line 1 `// SPDX-License-Identifier: Apache-2.0`)
  - `kernels/holosphere_v3_infer_sm86.cu`: `d450a1248700500ba039eaf510692473b586d945ab14af60d0bb31e6765b6b4c` (`45,496 B`, line 1 `// SPDX-License-Identifier: Apache-2.0`)
  - `kernels/ptxas_e2e_engine_zero_spill_receipt.json`: `fecf95268727d2f35ff36d5a953926b67b3bb6708300a8ed262bd2cb3ee7591d` (`cu_sha256` & `pre_spdx_cu_sha256` preserved for both modules)
  - `kernels/ptxas_s117_zero_spill_receipt.json`: `bf7000379210d68d6118cb1401e094297daac964a8b2d03aa4fbbdca0214a672`
  - `kernels/ptxas_v3_frontier_zero_spill_receipt.json`: `0e8df852c32594f190daa899a5c4312b780c6fdf405d6c848a2f4d72c7549ea3`
  - `verification_receipt.json`: `ae6fdabe4b67bdfabfa1a294f986b1431ee0b9567c9d3d02a841d06b504dcb86` (canonical self-hash `receipt_sha256 = 5f32a12c8df02063e20e2be72f0fcae9479aceedeca54161d48af52d359c299e` verified exact!)

---

## 3. Closure of Prior Findings & Live Status Check

- **`F1` (`README.md:61-72`):** **CLOSED** for corpus attribution (`Salesforce/wikitext` `wikitext-2-raw-v1` `CC-BY-SA-3.0`, Python stdlib `PSF-2.0`, SymPy/SciPy/NumPy `BSD-3-Clause`, `Moissanite-Labs`/`ml-os` `Apache-2.0` + `silisense` `MIT` / `license: null`), byte/doc/chunk counts (`18,402,047 B` / `1,000` / `2,246` + `2,927,192 B` / `151` / `357`), and `manifest_sha256` (`280ff5af...`).
  - **One Remaining Stale Live Status (`MEDIUM`, `README.md:26`):** `README.md:26` still says `Moissanite-Labs/silisense#2` is **`OPEN`**, whereas GitHub merged `silisense#2` live at `2026-11-26T06:28:02Z` (`d621fd00c95cf7b589a40a624ac73086cbb72239`). `holosphere#3` (`MERGED 1c790ac2`), `silikernels#4` (`OPEN`), and `weft#233` (`OPEN`) match live state. Note: `README.md` is not hashed inside `verification_receipt.json`, so updating `README.md:26` to **`MERGED` `d621fd00`** does not require regenerating `verification_receipt.json`!
- **`F2` (`kernels/*.cu` & `verification_receipt.json`):** **CLOSED** (`5/5` SPDX `Apache-2.0`, `4/4` `ptxas_*.json` match & preserve `pre_spdx_cu_sha256` confirmed by stripping line 1, `8/8` `bundled_kernels`, `3/3` `released_files`, self-hash exact).
- **`F3`–`F6` (`README.md:25,48-51,59,105-107`):** **CLOSED** (Flagship table + Limitations include prefill `tok/s` & `mJ/tok`, `Train mJ/tok`, `0.403x` speed, `1.258x` VRAM, `1.563x` train energy, single-seed `2026` vs Slot-6 `0.607 mJ/tok` harness caveat, `4.01 GiB below the 6.5 GiB ceiling` (`:59`, Low advisory note to place right beside allocated `2.486 GiB` rather than inside reserved `2,858 MiB` parenthetical; against reserved it is `3.709 GiB`), `20.51 us/tok CellOp (T=8192) / 21.52 us/tok E2E (T=16384)` citing `holosphere#3`, analytic `215.58x` (`0.8906 MiB`) label, `0` `N/A`/`TBD`/`TODO`, `0` `/home/` or secret leaks).
- **Re-Runs (`PASS`):**
  - CPU `run_e2e_inference.py --verify --weft-rollback-demo --generate --prompt "def cayley_su2(w):" --max-new-bytes 16`: `RC=0`, `verify.passed=true`, `receipt_sha256_match=true`, `0 / 945,280` syndromes, `weft_rollback_demo.passed=true` (`0.0` pi/logit drift), deterministic UTF-8 output (`device="cpu"`).
  - `publish_hf_artifact.sh ... --dry-run`: `RC=0`, `GATE_LEAK_SCAN=PASS`, `GATE_SHA256=PASS`, `HF_AUTH=user=ahrazzle orgs=M-Labs`, `DRY_RUN_COMPLETE=PASS` (`0` uploads).

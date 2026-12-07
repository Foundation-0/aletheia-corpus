# Hugging Face Pre-Upload Release Audit (`AUDIT-HF-HOLOSPHERE-V3-EXT`)

- **Date:** `2026-11-26`
- **Target Bundle:** `hf-releases/holosphere-v3-unified-sm86-15m/` (`ahrazzle/holosphere-v3-unified-sm86-15m`, `14` files, `0` live uploads, `14/14 PRE == POST SHA-256 OK`, `0` `__pycache__`)
- **Cross-Checked Source Receipts (`track-s114-holosphere-geometry-silicon/v3_scaleup/` & `publish/holosphere-pr4-e2e-engine/lean/`):**
  - `holosphere_v3_flagship_19p66m_results.json` (`payload_sha256 = 9c4d9f0916dc62ddd74fe7937603f754ea9a0f35316421af4aa01854d02e4629`)
  - `mlos_zone_b_s114_v3_flagship.json` (`receipt_sha256 = 1c019756ddc7c39534db5d39333dee0908ecfb2781e7813ff512383b435be7d3`)
  - `flagship_corpus_manifest.json` (`manifest_sha256 = 280ff5af8bdac00b5db5d9b0dea7e57c05e4c854b576387ddf18c5d1042b7691`)
  - `5` pure-`Init` Lean `4.36.0` modules (`51` theorems)
- **Router Protocol:** `SOP-11` (`ZERO` model, vendor, tier, or CLI harness identity in delegated prompts; CPU-only `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `--dry-run` only, `0` mutations)
- **Final Verdict:** **`NEEDS_FIX`** (Hold live Hugging Face upload ONLY for **docs/SPDX metadata & Law-4 claim-reconciliation fixes** below; **all cryptography, Extended Hamming `[16,11,4]` weights `0/945,280`, privacy/leak scan, CPU `--verify`/`--weft-rollback-demo`/`--generate`, and `SOP-13 --dry-run` gates PASSED cleanly!**)

---

## 1. Provenance & External 2-Family Verification Cohort

| Slot | Model / CLI Harness | Mode / Constraints | Raw Result | Verdict |
|---|---|---|---|---|
| External Auditor 1 | `claude 2.1.332` | Read-only `--strict-mcp-config --tools Read,Grep,Glob,Bash --disallowedTools Edit,Write,NotebookEdit` (`14` turns + `1` resume, `CUDA_VISIBLE_DEVICES=""`, `-I -B`) | `8,628 B`, `RC=0` | **`NEEDS_FIX`** (`2` `MEDIUM` + `4` `LOW` + `4` `INFO`) |
| External Auditor 2 | `vibe 3.1.4` (`--model zai-glm-5-3-flash`) | Read-only `--enabled-tools bash` vectorized bitwise `[16,11,4]` + Gate 1–6 check (`CUDA_VISIBLE_DEVICES=""`, `-I -B`, scratch cleaned) | `6,823 B`, `RC=0` | **`NEEDS_FIX`** (`1` `MEDIUM` + `1` `LOW` + `4` `INFO`) |
| Bundle Immutability & Direct Spot-Check | Local SHA-256 + `head` + `gh` check | Pre vs post `14/14` bundle file hashes, `kernels/*.cu` headers, `Moissanite-Labs/silisense` GitHub license metadata | `14/14 OK`, `0` `__pycache__` | Verified |

---

## 2. Gate Summary (`4/6` Technical Gates Clean, `2/6` Documentation/SPDX Gates `NEEDS_FIX`)

| Gate | Status | Key Observed Evidence |
|---|---|---|
| **1. Leak & Privacy** | **`PASS`** | Scanned all `13` non-weight text files across regexes for HF/GH/API/cloud tokens, PEM keys, credentials, local paths (`/home/`, `/Users/`, `C:\`, host `~/`), emails, IPs, hostnames/profile IDs: **`0` leaks** (`kernels/razor_abi_4byte_sys.h:147` ABI field `rollback_token_u32` is a benign struct name). Public slugs only (`Moissanite-Labs/{holosphere,silisense}`, `ahrazzle`). |
| **2. License & Attribution** | **`FAIL`** | `README.md` YAML frontmatter declares `license: apache-2.0`, corpus byte totals reconcile (`21,329,239 B` = `18,402,047` train + `2,927,192` eval), and `0` `N/A` placeholders — **HOWEVER:** `README.md` omits training-corpus license attribution (`CC-BY-SA-3.0` wikitext-2 legally requires attribution!) and `manifest_sha256` (`280ff5af…`), and all `4` `kernels/*.cu` files lack SPDX license headers (`1/5` headers including `razor_abi_4byte_sys.h:10`). |
| **3. Weights, `[16,11,4]` Syndromes & Hashes** | **`PASS`** | `model.safetensors` = `8,963,044 B`, SHA-256 `aebf0f8f3465ab5e20e0370eabbb9e2e65da2a6bcdc36b54fbd1b3d3744d9323`. Independent NumPy parity+syndrome decode from scratch across all `55` packed `uint64` layers / **`945,280` blocks**: **`0 / 945,280` syndrome errors** (plus synthetic 2-bit flip detected cleanly); `472,640` finite non-zero FP16 scales (`4.5000 bpw`), `15,234,817` total params, `8/8` `kernels/` & `5/5` Lean `4.36.0` (`51` theorems, `0` declaration-form `sorry`/`axiom`/`Classical.choice`/`native_decide`) match `verification_receipt.json` hashes & byte sizes identically. |
| **4. Honest Law-4 Reconciliation** | **`NEEDS_FIX`** | Numerical parity verified field-for-field against raw flagship/Slot-6 JSONs (`2.5832` vs `3.5933` `T8192` BPB `-1.010176`, `0.98476` vs `1.08777 mJ/tok`, `2895.78` vs `2302.11 MiB`, `4.768e-06` parity, all `4×12` 80-step ablation values & Zone-B receipts `a626142c…` / `1c019756…` clean) — **HOWEVER:** `README.md` has contradictory/incomplete prefill-energy & training-cost framing (`Findings 3–6`). |
| **5. Standalone CPU Execution** | **`PASS`** | Isolated `/usr/bin` venv (`python -I -B`, `CUDA_VISIBLE_DEVICES=""`, `device="cpu"`): `run_e2e_inference.py --verify --weft-rollback-demo` `RC=0` (`passed=true`, `0` syndromes, `0.0` `weft_pi` & logit drift on 2-bit DED rollback); `--generate` deterministic across repeated processes (`0a2020…`, greedy `20…` whitespace expected for uninstructed 600-step byte model). |
| **6. `SOP-13` Fail-Closed `--dry-run`** | **`PASS`** | `publish_hf_artifact.sh --type model --repo ahrazzle/holosphere-v3-unified-sm86-15m ... --sha256 aebf0f8f… --dry-run`: **`RC=0`**, `GATE_LEAK_SCAN=PASS`, `GATE_SHA256=PASS`, `HF_AUTH=user=ahrazzle orgs=M-Labs`, `DRY_RUN_COMPLETE=PASS` (`0` uploads). |

---

## 3. Consolidated Findings & Required Fixes Before Live Upload

| ID | Severity | Location | Finding | Concrete Fix |
|---|---|---|---|---|
| **`F1`** | **`MEDIUM`** | `README.md:46,93`; `verification_receipt.json` | Missing training-corpus attribution & `manifest_sha256` (`280ff5af…`). Card states only `"21.33 MB Open-License Multi-Domain Corpus"` without crediting **`wikitext-2-raw-v1` (`CC-BY-SA-3.0`, requires attribution)**, Python stdlib (`PSF-2.0`), SymPy/SciPy/NumPy (`BSD-3-Clause`), and `Moissanite-Labs` (`Apache-2.0`). Also note outside bundle: `flagship_corpus_manifest.json:31` labels `silisense` as `Apache-2.0` whereas GitHub reports `silisense` `license: null` (`silisense#2` still `OPEN`, `holosphere#3` `MERGED`). | Add a concise `## Training Corpus & Licenses` section to `README.md` listing the `4` domains, exact licenses (`CC-BY-SA-3.0`, `PSF-2.0`, `BSD-3-Clause`, `Apache-2.0`), byte/doc counts (`18.40 MB` train / `2.93 MB` eval), and `manifest_sha256` (`280ff5af8bdac00b5db5d9b0dea7e57c05e4c854b576387ddf18c5d1042b7691`); fix `silisense` status/license note if cited. |
| **`F2`** | **`MEDIUM`** | `kernels/holosphere_h256_chunk32_sm86.cu`, `kernels/holosphere_v3_ext.cu`, `kernels/holosphere_v3_frontier_sm86.cu`, `kernels/holosphere_v3_infer_sm86.cu` (line 1) | Missing SPDX license headers on all `4` bundled `.cu` files (only `kernels/razor_abi_4byte_sys.h:10` carries `// SPDX-License-Identifier: Apache-2.0`). Confirmed directly by `head -n 12 kernels/*.cu`. | Prepend `// SPDX-License-Identifier: Apache-2.0` to all `4` `.cu` files, then update `verification_receipt.json` (`bundled_kernels` SHA-256 + byte lengths + receipt self-hash) and re-run `run_e2e_inference.py --verify`. |
| **`F3`** | **`MEDIUM`** | `README.md:50-51` vs `README.md:92` | Prefill-energy contradiction / missing context: `:92` states pre-registered prefill energy `FAIL` (`3.891` vs `0.607 mJ/tok` in Slot-6), while `:50-51` presents `0.98476` vs `1.08777 mJ/tok` as lower without noting that the flagship `Row0` baseline itself ran `1.79×` higher than Slot-6's `0.607 mJ/tok` (so `Row3` `0.98476` remains above Slot-6 `0.607`), and that the flagship head-to-head is a post-hoc, single-seed (`2026`) measurement. | Disclose in `README.md` Scope & Honest Limitations that flagship prefill `0.98476` vs `1.08777 mJ/tok` is post-hoc single-seed (`2026`), note Slot-6 `Row0 = 0.607 mJ/tok`, and state that energy ranking depends on measurement harness. |
| **`F4`** | **`LOW`** | `README.md:48-51,93` | Training-cost caveats left out of Limitations prose & prefill `tok/s` omitted from flagship table (`Row3` trains at `0.403×` speed `15,813.6` vs `39,260.5 tok/s`, uses `1.258×` VRAM `2,895.78` vs `2,302.11 MiB`, and uses `3.925` vs `2.511 mJ/tok`; flagship table omits prefill `74,163.44` vs `65,811.16 tok/s`). | Add explicit training throughput (`0.403×`), VRAM (`1.258×`), training energy, and single-seed (`2026`) disclosures in Limitations (and optionally add prefill `tok/s` column). |
| **`F5`** | **`LOW`** | `README.md:59` | `"4.01 GiB headroom on an 8 GiB laptop GPU"` mislabels headroom vs the **`6.5 GiB` ceiling** (`6.5 - 2.486 = 4.014 GiB`); actual headroom under `8 GiB` minus `2,858 MiB` reserved is `5.21 GiB`. | Reword to `"4.01 GiB below the 6.5 GiB ceiling"`. |
| **`F6`** | **`LOW`** | `README.md:25` | `"21.52 us/tok v3_d512 CellOp"` swaps CellOp (`20.51 us`) vs E2E (`21.52 us`), neither `21.52 us/tok` nor `148,382 tok/s` ships a receipt inside the bundle, and `215.58×` state ratio (`192.0 / 0.8906 MiB` exact unrounded) is an analytic `B=2` prediction. | Fix label (`21.52 us/tok E2E` or `20.51 us/tok CellOp`), cite `holosphere#3` for kernel benchmarks not receipted locally, and label `215.58×` as analytic `B=2` budget (`0.8906 MiB`). |

# SOP-11 External Audit Report — `SiliInkling-2-Mini-FormA` (`Inkling-2-Mini` Form A Drop-In)

**Audit Scope:** Public Hugging Face Release Bundle (`$HOME/hf-releases/staging-siliinkling-2-mini-forma-v2/` -> [`ahrazzle/SiliInkling-2-Mini-FormA`](https://huggingface.co/ahrazzle/SiliInkling-2-Mini-FormA))
**Originating Tracks:** `Track S183c` (`PREREG-W22-INKLING2-FORMA`) and `Track S183d` (`EXP-Q82b` / `PREREG-W22-INKLING2-FORMA-S2`)
**Date:** 2026-11-27
**Execution Constraint:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `< 800 MiB` RAM; zero PyTorch weight loads; GPU lock retained by `silqing-formb-gpu`), zero Claude models or CLIs (`SOP-11` anti-monoculture)
**Final Joint Disposition:** **`PASS` (`HIGH=0, MED=0` across BOTH independent non-Claude external reviewers at `R5`, plus post-`R5` `LOW=1` receipt cleanup verified cleanly before final upload)**

---

## 1. CLI Provenance Log (`SOP-11` Zero-Claude Anti-Monoculture)

All external prompts omitted model, vendor, tier, and CLI names (`K-06` blind prompts) and ran against read-only (`chmod -R a-w`) temporary snapshots inside `$HOME/.cache/aletheia-snaps/s183cd_inkling_forma_audit/` (immediately wiped post-verdict).

| Round | Verifier CLI | Model ID | Invocation Flags | Snapshot Manifest SHA-256 | Result |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **R1** | `vibe` | `mistral-large-4-0` | `--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 45 --time-limit 480 --output text` | `420352e638507938babb5c4043a15fbff379a0e0e7131955ab75b48ed92593d5` | `HIGH=0, MED=2, LOW=3` (`NEEDS-FIX`, `RC=0`) |
| **R1** | `muse exec` | `muse-wonder-full-1.0` | `--reasoning-effort low --max-model-steps 30 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --no-session-log --json` | `420352e638507938babb5c4043a15fbff379a0e0e7131955ab75b48ed92593d5` | `HIGH=3, MED=12, LOW=6` (`NEEDS-FIX`, `RC=0`) |
| **R2** | `vibe` | `mistral-large-4-0` | Same R1 flags against `r2` read-only snapshot | `03eb7c5f35e20e3b2dedf60782c12adef93a806a34ea286fa04f9b0210ad6619` | `HIGH=0, MED=0, LOW=0` (`PASS`, `RC=0`) |
| **R2** | `muse exec` | `muse-wonder-full-1.0` | Same R1 flags against `r2` read-only snapshot | `03eb7c5f35e20e3b2dedf60782c12adef93a806a34ea286fa04f9b0210ad6619` | `HIGH=0, MED=2, LOW=4` (`NEEDS-FIX`, `RC=0`) |
| **R3** | `vibe` | `mistral-large-4-0` | Same R1 flags against `r3` read-only snapshot | `475c518454581e580a06c40ac99288ebd5e7bb4a834d84b42f56faa7d27cbf82` | `HIGH=0, MED=0, LOW=0` (`PASS`, `RC=0`) |
| **R3** | `muse exec` | `muse-wonder-full-1.0` | Same R1 flags against `r3` read-only snapshot | `475c518454581e580a06c40ac99288ebd5e7bb4a834d84b42f56faa7d27cbf82` | `HIGH=0, MED=4, LOW=5` (`NEEDS-FIX`, `RC=0`) |
| **R4** | `vibe` | `mistral-large-4-0` | Same R1 flags against `r4` read-only snapshot | `c38353952da1dd3fdae6c79e66a0eda3bac1f91749faf9c692dca4786f67863a` | `HIGH=0, MED=0, LOW=1` (`PASS`, `RC=0`) |
| **R4** | `muse exec` | `muse-wonder-full-1.0` | Same R1 flags against `r4` read-only snapshot | `c38353952da1dd3fdae6c79e66a0eda3bac1f91749faf9c692dca4786f67863a` | `HIGH=0, MED=2, LOW=3` (`NEEDS-FIX`, `RC=0`) |
| **R5 (Final)** | `vibe` | `mistral-large-4-0` | Same R1 flags against `r5` read-only snapshot | `ad2ff20ffcc31856991f3599457fba9b90f03a07354b22f4b08d50fb6acba588` | **`HIGH=0, MED=0, LOW=0`** (`PASS`, `RC=0`) |
| **R5 (Final)** | `muse exec` | `muse-wonder-full-1.0` | Same R1 flags against `r5` read-only snapshot | `ad2ff20ffcc31856991f3599457fba9b90f03a07354b22f4b08d50fb6acba588` | **`HIGH=0, MED=0, LOW=1`** (`PASS`, `RC=0`) |

---

## 2. Findings & Remediation Closure Matrix (`R1`–`R5`)

| Cycle | Findings Summary | Resolution & Verification | Status |
| :--- | :--- | :--- | :--- |
| **R1→R2** | `muse` `HIGH=3, MED=12, LOW=6` / `vibe` `MED=2, LOW=3`: `_a16_h4_gemv_b1_triton_kernel` added `2*ov*sc*xv` without subtracting `2*k_old*sc*xv` on overflow entries; `model_type="inkling2_loop"` bypassed `trust_remote_code=True` fail-closed loading; `to_hyst2_cuda` skipped sibling subtrees/FP32 buffers; `GlobalHyst2Pool.maybe_admit` lacked duplicate-key Kirchhoff protection; missing `CSR`/`k_bits`/row-alignment/bounds checks, `_CpuRamNormedEmbedding.num_embeddings/.embedding_dim`, `set_loop_num_passes`, `moe_intermediate_size` fallback, text-only vision guards, `KILL_FALSIFIED` & sample-size disclosures, and `Thinking Machines Lab, Inc.` Apache-2.0 copyright notice. | Fixed overflow delta `2*(ov - k_old)*sc_ov*xv` across `K_BITS in {2,3,4}` (`modeling_siliquant_inkling2.py`), set distinct `model_type = "siliquant_inkling2"` (`configuration_siliquant_inkling2.py` + `config.json`), hardened CSR/`k_bits`/alignment/`GlobalHyst2Pool`/`to_hyst2_cuda`/multimodal checks, added `NOTICE_UPSTREAM_LICENSE.txt` & dual copyright `LICENSE`, disclosed `KILL_FALSIFIED` (`1/4`), exact sample counts (`n=4/6/2/1`), `bos_token_id: null`, `do_sample=False`, and `wire_accounting`. | **CLOSED** (`vibe` R2 `HIGH=0, MED=0, LOW=0`) |
| **R2→R3** | `muse` `MED=2, LOW=4`: `_validate_csr_metadata` skipped tail validation on `n_col==0` and duplicate/unsorted `(row, col)` entries (`MED-1`); per-token `_validate_csr_metadata` `.item()` sync overhead on `forward()` plus unlabeled `3.608 tok/s` pre-hardening telemetry (`MED-2`); `PREREG` conjunct gaps (`LOW-1`); unarchived `62.7x` microbenchmark scope (`LOW-2`); `clear_cuda` stats reset (`LOW-3`); stale `processor_config.json` vs `vision_config` note (`LOW-4`); derivative holder alignment in `LICENSE`. | Enforced `rp_end == n_col` on `n_col==0` and vectorized sorted/unique `(row, col)` validation; added cached `SiliquantA16Linear.validate_csr_once()` & `_PackedExpertStorage.slice_single_packed()` validation with `validate_csr=False` on verified decode kernels; reconciled all pre-registered conjuncts across `README.md` & receipt; scoped `3.608 tok/s` / `11.668025 J/tok` to pre-hardening build; removed `processor_config.json` locally and explained `vision_config` retention (`validate_architecture()`). | **CLOSED** (`vibe` R3 `HIGH=0, MED=0, LOW=0`) |
| **R3→R4** | `muse` `MED=4, LOW=5`: un-invalidated `validate_csr_once` & `_slice_cache` on in-place weight load (`MED-1`); `verify_load_syndrome_sample` stopped after first linear (`MED-2`); receipt top-level `"status": "PASS"` contradicted `overall_verdict: KILL_FALSIFIED` (`MED-3`); energy table labeled `"Shipped Form A"` despite pre-hardening telemetry (`MED-4`); lone `image_grid_thw`/video kwargs (`LOW-1`); `_unpack_rows` `.item()` syncs (`LOW-2`); `chatter_cut_frac=1.0` when `lru_swaps==0` (`LOW-3`); `_get_codebook_i8` `"cuda"` key (`LOW-4`); `62.7x` microbenchmark in headline (`LOW-5`). | Added `_load_from_state_dict` invalidation & tensor `_version` fingerprinting + `_row_csr_cache` across `SiliquantA16Linear` and `_PackedExpertStorage`; expanded `verify_load_syndrome_sample()` across every linear & quantized MoE bank; split receipt `"overall_verdict": "KILL_FALSIFIED"` and `"payload_integrity_status": "PASS"`; relabeled energy rows `"Pre-Hardening Form A ... (not post-audit code)"`; demoted unarchived `62.7x` note out of headline; rejected all multimodal kwargs; canonicalized `_canonical_device`; returned `chatter_cut_frac = 0.0` when `lru_swaps == 0`. | **CLOSED** (`vibe` R4 `HIGH=0, MED=0, LOW=1`) |
| **R4→R5** | `muse` `MED=2, LOW=3` / `vibe` `LOW=1`: `a16_h4_fused_gemv_b1` fallback omitted `validate_csr=False` (`MED-1`); `verify_load_syndrome_sample` crashed on slab-backed MoE layers where buffers are nulled (`MED-2`); fingerprints lacked `data_ptr()` + `dtype` for `.data = ...` swaps (`LOW-1`); `bind_cuda` didn't canonicalize device or resize `_shared_scratch` (`LOW-2`); unbacked base-bundle `Pass@1` bracket denominators in `README.md:76` (`LOW-3`); `verify_sample_syndrome` return-value docstring nit (`vibe LOW-1`). | Forwarded `validate_csr=False` in `a16_h4_fused_gemv_b1` fallback; added `verify_tuple_sample_syndrome()` routing both slab-backed (`_expert_slabs`) & raw-buffer MoE projections cleanly with buffer-None guards and explicit docstring contract; added `data_ptr()` + `dtype` to CSR/packed fingerprints; canonicalized `bind_cuda` device compare + `_shared_scratch` shape check; replaced bracketed base-bundle denominators with exact stored `STAGE1_VERDICT.json` float rates. | **CLOSED** (`vibe` R5 `HIGH=0, MED=0, LOW=0`; `muse` R5 `HIGH=0, MED=0, LOW=1`) |
| **Post-R5 Nit** | `muse` R5 `LOW-1`: `siliquant_verification_receipt.json:79` `receipt_regenerated_reason` contained `"Round-5 post-audit hardening:"`. | Reworded to `"Post-audit hardening: ..."`, recomputed `payload_sha256` (`e8d9b0a8...`), verified `audit-check` PASS on `siliquant_verification_receipt.json` and full `publish_hf_artifact.sh` gates cleanly prior to final Hub commit. | **CLOSED** |

---

## 3. Deterministic CPU-Only Verification (`CUDA_VISIBLE_DEVICES=""`, Zero Weight Load)

- **Code & Unit Verification (`R1`–`R5`, `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`):**
  - **Fail-Closed `AutoConfig` & `AutoTokenizer`:** `AutoConfig.from_pretrained(..., trust_remote_code=False)` raises `ValueError` (`model_type="siliquant_inkling2"`); `trust_remote_code=True` succeeds cleanly; `AutoTokenizer` loads with `bos_token_id is None, eos_token_id == 200006`.
  - **Overflow Delta & Dequant Parity (`k_bits in {2, 3, 4}`):** Verified `unpack_a16_tensor` CSR override matches reference `2*(ov - (u + lo_val))*sc*xv` algebra (`max_diff < 1e-5`) and exact `SiliquantA16Linear.forward()` parity vs dense `F.linear`.
  - **CSR Fingerprinting, Cache Invalidation, & No-Sync Paths:** Verified `_validate_csr_metadata` rejects `n_col==0` non-zero tail, non-monotonic `rowptr`, OOB columns, partial CSR trios, and duplicate/unsorted within-row `(row, col)` while allowing same columns across distinct rows; verified `_load_from_state_dict`, in-place `.copy_()`, and same-shape/same-device `.data = new_tensor` (`data_ptr()` + `dtype` + `_version`) all invalidate `_csr_validated` / `_row_csr_cache` / `_slice_cache`; verified spy count `0` on `a16_h4_fused_gemv_b1(..., validate_csr=False)` fallback.
  - **Slab-Backed MoE Load-Time SECDED & Guards:** Built tiny CPU model, ran `build_contiguous_slabs_inplace()` (`moe0.gate_up_proj.verify_sample_syndrome() == 0` when buffers nulled), confirmed `verify_load_syndrome_sample() == 24` across quantized linear + slab-backed MoE banks; verified multimodal rejection (`pixel_values`, `image_grid_thw`, `mm_encoder_outputs`, `pixel_values_videos`), `GlobalHyst2Pool` `chatter_cut_frac == 0.0` at `lru_swaps == 0` and canonical device handling, and `receipt` canonical `payload_sha256`.
- **Integrity & Hygiene Gates (`$HOME/hf-releases/staging-siliinkling-2-mini-forma-v2/`):**
  - `sha256sum -c SHA256SUMS` (`37/37 OK`); `file_sha256` covers `38` files + `siliquant_verification_receipt.json` = `39` shipped files; `processor_config.json` removed locally and remotely.
  - `publish_hf_artifact.sh`: `GATE_NO_PYCACHE=PASS`, `GATE_LEAK_SCAN=PASS`, `GATE_INTERNAL_IDS=PASS`, `GATE_SHA256SUMS=PASS`.
  - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <file> --safety-scan --strict-ancestors`: **`PASS`** (`0` leaks, `0` CRLF, `0` symlinks, `0` safety/ancestor findings across `README.md`, `modeling_siliquant_inkling2.py`, `configuration_siliquant_inkling2.py`, `config.json`, `siliquant_verification_receipt.json`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, and `SHA256SUMS`).

---

## 4. Live Public Hugging Face Release Inventory

- **Repository URL:** [`https://huggingface.co/ahrazzle/SiliInkling-2-Mini-FormA`](https://huggingface.co/ahrazzle/SiliInkling-2-Mini-FormA) (`HTTP 200`, `private=False`, `39` shipped files excluding `.gitattributes`, `processor_config.json` deleted from Hub)
- **Live Commit SHA:** [`b240c53ef5b82a83226eb12a900d6a6ae2d59ee6`](https://huggingface.co/ahrazzle/SiliInkling-2-Mini-FormA/commit/b240c53ef5b82a83226eb12a900d6a6ae2d59ee6)
- **Registered Collection:** [`https://huggingface.co/collections/ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768`](https://huggingface.co/collections/ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768) (`in_collection=True`; `SiliQuant Flagships` reserved for Form B `Silqing`)
- **Key Verified SHA-256 Digests (`$HOME/hf-releases/staging-siliinkling-2-mini-forma-v2/`):**
  - `README.md`: `52d622ab329a724024eb32f2dc3df0ce01fbb8d83338d1737ac0543a214907b6`
  - `modeling_siliquant_inkling2.py`: `da0a30554c11929adcff0df0595f749a172bbf2e0aee6927253d54b8ffc829b4`
  - `configuration_siliquant_inkling2.py`: `f72ce0846234196b420e033d8def0676a9a357db8f3d1f10d92bb37517302552`
  - `config.json`: `bb8e375399e54a05d0527e0de0dee892cec9bce176ce43116f0a400184a22a6f`
  - `SHA256SUMS`: `c866f01dff00b04317a4a6666fbb01eb4515ec9ccbe3859f83a136b1d5524cc`
  - `siliquant_verification_receipt.json`: `ec28dd638014781b33a111c21d86a0c22ad80b55bcafcb73e0f17c1440af1585` (`payload_sha256`: `e8d9b0a8ae6feb5c7cb3aba46ad71a277e9a5e334470a480d6cc18825b6c3c7f`)
  - `LICENSE`: `be8d8333f97b8c73198875074125a675c9899a3a4b0bcd4693277bb96626f54a`
  - `NOTICE_UPSTREAM_LICENSE.txt`: `2d9da8deed3729d395fac51bbdebe5ab82d70ccfe2a870b71a0cfd1034d226a0`

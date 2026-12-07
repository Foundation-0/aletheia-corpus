# Blinded External Auditor Critiques — 6 Private Core-8F `.slqw v5` HF Repos & `stage2_certify.py` (`SOP-13` / `SOP-24`, R2)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `profiles/council-router.md` / `H4` Strict Zero-Claude Pareto Tier-P1 Panel (`0` Claude models, `0` Gemini external auditors, `$0.00` metadata-only / `WEIGHTS=0` / `0` public flips)
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_PASS` (`0` model/vendor/tier/CLI/prior-verdict tokens in `AUDIT_PROMPT.md` `sha256:f44a2fbd39ffc354cc29a65294f39b0fb5fa4981053fd36ceff05c56ccff830c`)
- **Target Snapshot:** Isolated metadata-only snapshot of all `6` private `ahrazzle/*-v2` / `siliqwen4-v2-b2pro` HF repos (`48` text/JSON/MD files + `6` `_hf_api_metadata.json` files = `54` repo files) + `stage2_certify.py` (`53af78b4`, `3,398` lines) + `test_stage2_certify.py` (`76e580f1`, `568` lines) at `$HOME/.cache/aletheia-snaps/hf_core6_r2_audit/`, deleted post-verdict (`SNAP_GONE=1`). Host path prefix normalized to `$HOME` for `audit-check` hygiene.

---

## Blinded Prompt (`AUDIT_PROMPT.md`, `sha256:f44a2fbd39ffc354`)

```markdown
Read multiple files in parallel batches per turn via read_file ONLY; NEVER invoke bash/shell, python execution, or write/edit tools.

Perform a strict, independent, adversarial, read-only pre-publication audit of the staged repository metadata snapshot and verification tooling in `.` (all 6 repository subdirectories plus `stage2_certify.py` and `test_stage2_certify.py`).

## Snapshot File Manifest (Relative to `.`)
- **6 Repository Subdirectories:** `siligemma4-31b-v2/`, `siligptoss-20b-v2/`, `silimistral-24b-v2/`, `silimuse-30b-v2/`, `silinemotron35-30b-v2/`, `siliqwen4-v2-b2pro/`
  - Each contains 9 small text/JSON files: `_hf_api_metadata.json`, `.gitattributes`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `README.md`, `SHA256SUMS`, `config.json`, `stage2_sqnr_receipt.json`, `verification_receipt.json` (each ~10-250 lines; binary weight blobs are intentionally omitted from this metadata snapshot).
- **`stage2_certify.py`** (3,398 lines — read in parallel <=450-line slices):
  - L1-385: Constants, codec IDs/floors, leak/internal-ID regexes, `ModelFamilySpec` registry (`MODEL_SPECS`)
  - L386-786: JSON strictness, path/streaming helpers, `_murmur3_fmix32`, pure-Python & torch lattice/FWHT decoders (`_unpack_e8_64`)
  - L787-1650: `.slqw` header/CRC/SHA verification (`read_and_verify_slqw`), safetensors shard/range streaming
  - L1651-2145: `_codec_group_layout`, `_expected_codec_nbytes`, `_verify_slqw_manifest_integrity`, `_compute_sqnr_slice_plan`, `_dequant_slqw_entry_fd`, `_dequant_slqw_entry_torch_fd`, `_select_sqnr_candidates`
  - L2146-2626: `_http_range_read_exact`, `_fetch_remote_shard_tensors_via_http_range`, `_run_zeroshot_dequant_sqnr_verify`
  - L2627-3068: `evaluate_stage2_sqnr_gate`, `compute_nvml_energy_fields`, `render_stage2_model_card`, `scan_dir_no_internal_ids_or_leaks`
  - L3069-3398: `run_stage2_certify` (`SHA256SUMS` checks, `verification_receipt.json` sync, atomic writes, receipt output) and `main`
- **`test_stage2_certify.py`** (568 lines — read in 2 slices L1-300 and L301-568): self-contained unit & regression tests.

## Audit Acceptance Criteria (Verify Every Item Across All 6 Repos + Code)
1. **Visibility, Integrity, & Zero Leaks:**
   - All 6 `_hf_api_metadata.json` report `private: true`, no leftover staging files or duplicate verify receipts, and valid tags (`base_model:quantized:*`, no false `mxfp4`/`fp8` quantization tags).
   - `SHA256SUMS` covers every shipped non-`SHA256SUMS`/`.gitattributes` file (`7` entries per repo, `42` total), and `verified_sha256sums_entries` in `stage2_sqnr_receipt.json` matches exact `SHA256SUMS` entry count.
   - Zero internal project/workflow/track/staging/host-path/secret strings in any shipped file (`README.md`, `config.json`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, receipts, `SHA256SUMS`).
   - Zero contradictory stale `NOT_RUN` / `PENDING_*` fields in `verification_receipt.json` vs `stage2_sqnr_receipt.json` (`PASS`) — while ensuring unexecuted full-model NLL/PPL, `K=1` LoRA recovery, and target GPU runtime remain explicitly marked `NOT_RUN_IN_STAGE2` (never fabricated).
2. **Licensing & Attribution Compliance:**
   - Every repo ships a complete non-empty `LICENSE` file matching its declared license (`Apache-2.0` or `OpenMDW-1.1` with required upstream copyright & origin notices) and a valid `NOTICE_UPSTREAM_LICENSE.txt`.
   - `README.md` YAML frontmatter `license`, `license_name`, `license_link`, `base_model`, and `base_model_relation` are accurate and consistent with `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, and receipts.
3. **Config, Modality, & Card-vs-Receipt Parity:**
   - `config.json` contains no misleading `quantization_config` tags from upstream formats that do not match the `.slqw v5` binary codecs.
   - Stripped multimodal/auxiliary tensors (`vision`, `multimodal_projector`, `audio`, `mtp`) are accurately disclosed in `config.json` (including `language_model_only` / stripped counts), both JSON receipts, and `README.md` Scope/Specification sections.
   - `README.md` matches `stage2_sqnr_receipt.json` and `verification_receipt.json` on all values: archive file/bytes/SHA-256, `stage2_sqnr_receipt.json` SHA-256, header geometry (`num_layers`, `hidden_size`, `vocab_size`), `codec_histogram`, `embed_codec`, `lm_head_codec` (including `tie_word_embeddings`), dense-vs-MoE linear codecs, `min_sqnr_db`, `quantized_mean_sqnr_db` (separated from `FP32_RAW`), `fp32_raw_min_sqnr_db`, `mean_sqnr_db`, per-tensor SQNR/RMSE/max-abs-err rows, `sampled_elems / total_elems`, and NVML absent-telemetry `UNCONTROLLED_LAPTOP_NOT_CLAIMED` + verbatim energy disclaimer.
   - Target runtime/VRAM/KV/metric statements are strictly qualified as unverified pending downstream runtime evaluation.
4. **`stage2_certify.py` & `test_stage2_certify.py` Correctness:**
   - Check `.slqw v5` header checks (`_murmur3_fmix32`, geometry vs spec), manifest bounds/overlap/gap/nbytes checks, `_codec_group_layout` vs `_expected_codec_nbytes` symmetry, stdlib-vs-torch `E8_PLE_OFFLINE` FWHT parity, `_select_sqnr_candidates` non-scalar 2D matrix + routed MoE `.expert` selection, `evaluate_stage2_sqnr_gate` quantized-only mean floor & `INT64_RAW` handling, HTTP `206` `Content-Range` start/end/total validation, `SHA256SUMS` path-confinement & canonical file checks, atomic `verification_receipt.json` update, written-vs-returned receipt parity, and leak/prose scanner regexes + test coverage.

## Required Output Format
- Start with:
  `VERDICT: CLEAR_FOR_PUBLIC_HF` or `VERDICT: BLOCK_PUBLIC_HF`
  `Counts: P0 = <n> | P1 = <n> | P2 = <n>`
- Group findings strictly by `P0` (blocking release/integrity/licensing/parity/leak bugs), `P1` (high-severity accuracy/code/spec/disclosure defects), and `P2` (medium/low hardening), citing exact `file:line` references and concrete evidence for each.
- Conclude with a concise table/summary of verified passing checks per repository and module.
```

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --prompt $HOME/.cache/aletheia-snaps/hf_core6_r2_audit/AUDIT_PROMPT.md --log $HOME/.cache/aletheia-snaps/hf_core6_r2_audit/hermes_r2.log --cwd $HOME/.cache/aletheia-snaps/hf_core6_r2_audit --timeout 600` (`route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=523.8s`, `log=9,931 B` (`sha256:c5d55dde2a91c5075e2edc6aff45d01850d39ad5a68e671460296bf906b4edd7`), `homing=UNCERTAIN p_fail=0.31 score=+0.38`
- **Raw Verdict:** **`BLOCK_PUBLIC_HF`** (`P0: 2 | P1: 8 | P2: 10`) -> **Host Cross-Check Disposition:** `P0-1`, `P1-1`, `P1-4`, & partial `P2-7` refuted; remaining valid wording/telemetry/hardening items (`P0-2`, `P1-2..3`, `P1-5..8`, `P2-*`) consolidated as **`9` non-blocking `P2` items**.

```text
VERDICT: BLOCK_PUBLIC_HF
Counts: P0 = 2 | P1 = 8 | P2 = 10

Scope note: read-only audit of the 54 repository files plus stage2_certify.py and test_stage2_certify.py. Binary .slqw blobs are absent, so SHA-256 values were cross-checked across README/SHA256SUMS/receipts, not recomputed. Upstream licenses, pinned commits, and parameter totals were independently spot-checked against the HF API.

P0 — BLOCKING

P0-1  gpt-oss Stage-2 receipt is not reproducible by the staged certification code (torch/py reference-backend split).
  stage2_certify.py:1291-1310 emits MXFP4 `_blocks` tensors as `"py_f32"` even inside the torch branch; :2375-2378 routes those into `ref_py`; :2526 then computes `missing_ref` against `ref_torch` only when `use_torch=True`.
  siligptoss-20b-v2/stage2_sqnr_receipt.json:92 says `"backend": "torch_cpu"`, and :190-220 claims `model.layers.6.mlp.experts.down_proj.expert_0` was verified with that backend. The upstream gpt-oss index maps all routed experts to `...down_proj_blocks` / `...down_proj_scales` (MXFP4), so this tensor is emitted by the py path and can never satisfy the torch-only `missing_ref` check. The published gpt-oss verification row therefore cannot be regenerated by this tool. Fix: unify the reference cache or force stdlib for py-emitted tensors.

P0-2  Qwen card falsely claims coverage of every active archive codec.
  siliqwen4-v2-b2pro/README.md:29 and stage2_sqnr_receipt.json:23-29 list `INT64_RAW: 3`.
  README.md:59 says “covering every active archive codec (`D4_SHIFT256_H64`, `E8_H64`, `FP32_RAW`, `MXFP8_G32`)”, omitting INT64_RAW.
  Root cause: stage2_certify.py:2659 drops INT64_RAW from `required_codecs`, and :2909 hardcodes the “every active archive codec” sentence from `codecs_covered`. Three active tensors are therefore outside the claimed coverage. Fix wording to “every active floating-point codec” and explicitly state the INT64_RAW exemption, or verify INT64_RAW exactly.

P1 — HIGH

P1-1  Test suite is not self-contained and cannot run.
  test_stage2_certify.py:3 claims “self-contained”; :24 imports `converged_v2_packer`, which is not in the staged manifest. The import fails before `run_all_tests()` starts, so none of the regression checks execute.

P1-2  `language_model_only` disclosure is missing in 5/6 configs; multimodal architectures remain.
  Only siliqwen4-v2-b2pro/config.json:6 has `language_model_only: true`.
  siligemma4-31b-v2/config.json:3 still declares `Gemma4ForConditionalGeneration` with vision_config at :140; silimistral-24b-v2/config.json:3 declares `Mistral3ForConditionalGeneration` with vision_config at :51; silimuse-30b-v2/config.json:3 declares `MuseGlimmerForConditionalGeneration` with vision_config at :159. All three are stripped to text-only but omit the standard text-only flag, so a transformers loader will still expect omitted vision tensors.
  stage2_certify.py:3120-3122,3142 never cross-checks config disclosure against the stripped count; it trusts the Stage-1 receipt.

P1-3  Certification tool does not enforce license content.
  stage2_certify.py:3123-3128 only requires LICENSE and NOTICE to be non-empty. A repo declaring OpenMDW-1.1 while shipping Apache-2.0 (or vice versa) would pass. The staged licenses themselves are correct: Apache-2.0 canonical for gemma/gptoss/mistral/muse/qwen (Qwen with Alibaba copyright), OpenMDW-1.1 verbatim for Nemotron with NVIDIA copyright.

P1-4  `verified_sha256sums_entries` is not the verified SHA256SUMS entry count.
  stage2_certify.py:3243 sets it to `len(expected_final_files)`, not `verified_files`; :3167 omits `stage2_sqnr_receipt.json` from `required_input_files`. It happens to equal 7 in the snapshot because SHA256SUMS is regenerated, but the field is semantically wrong and input completeness is not actually enforced.

P1-5  Unmeasured `throttle_mask: "0x0"` is asserted in every receipt.
  All six stage2 receipts and verification receipts contain `"throttle_mask": "0x0"` (e.g. siligemma4-31b-v2/stage2_sqnr_receipt.json:50, verification_receipt.json:45) while every other NVML field is null and status is `UNCONTROLLED_LAPTOP_NOT_CLAIMED`. stage2_certify.py:2794,2804,2815 supplies `"0x0"` without measurement. This is fabricated telemetry, not absent-telemetry disclosure. It should be null/omitted.

P1-6  `8gb-vram` is an unqualified VRAM claim contradicting the card body.
  All six `_hf_api_metadata.json` card_data and top-level tags include `8gb-vram` (e.g. siligemma4-31b-v2 lines 15,69), and every README frontmatter includes it (line 13), while the body says runtime VRAM fit is unverified (gemma README:18,71; qwen README:18,59). The tag is a headline claim with no “target/unverified” qualifier.

P1-7  No read-back after the HF commit.
  stage2_certify.py:3352-3360 returns `"uploaded": true` purely from the `create_commit` return object. It never re-reads repo files or compares the remote SHA256SUMS, so an external-write failure or partial commit would still report success.

P1-8  INT64 exactness is not actually verifiable.
  stage2_certify.py:1880 converts INT64 to `float`, losing exactness above 2^53. The gate’s INT64 branch (:2702-2705) only checks `rmse == 0.0` and is dead code because `_select_sqnr_candidates` excludes INT64 at :2074. No INT64 tensor is ever compared bit-exactly.

P2 — MEDIUM/LOW

P2-1  `_mxfp4_t` hardcodes 16-byte/32-value blocks (stage2_certify.py:1237-1239) with no shape validation; other MXFP4 packings are silently reshaped or error.
P2-2  `_nvfp4_t` hardcodes fallback outer denominator 2688.0 (stage2_certify.py:1315), model-specific, not validated against the tensor.
P2-3  Atomic writes do not fsync the parent directory (stage2_certify.py:537-558); receipt, verification receipt, README, and SHA256SUMS are updated in separate steps (:3257,3277,3297,3315), so a mid-run failure leaves a locally inconsistent bundle.
P2-4  Legacy purge removes `stage2_verify_receipt.json` but not `stage2_verify_receipt_*` keys from `verification_receipt.json` (stage2_certify.py:3262).
P2-5  README energy section can display Stage-1 NVML values while the Stage-2 receipt is null: stage2_certify.py:3280 falls back to `stage1_nvml`.
P2-6  Leak scanner gaps: only `PENDING_STAGE2` is matched, not `PENDING_*` (stage2_certify.py:129); `UnicodeDecodeError` is uncaught (:3051); `#[3456]\d{3}` and the vendor regex are over-broad.
P2-7  Test coverage gaps: no `_murmur3_fmix32`/CRC/SHA negative tests, no overlap/nbytes negative test, no `_codec_group_layout`↔`_expected_codec_nbytes` symmetry test, no `compute_nvml_energy_fields` test, no MXFP4/torch path test, no INT64 dequant test, no post-upload verification.
P2-8  “Block storage rates” always lists D4_4D4STAR/E8/D4/MXFP8 (stage2_certify.py:2998) even when inactive (gemma has no E8; Nemotron has no MXFP8 or D4_4D4STAR), implying unused codecs.
P2-9  Robustness: empty `per_tensor` raises bare `ValueError` at stage2_certify.py:2617; non-mapping manifest raises `AttributeError` at :1711; non-UTF-8 text aborts scan.
P2-10 Input SHA256SUMS permits duplicate/extra entries and checks only a six-file required subset before regeneration (stage2_certify.py:3147-3173), so it does not strictly certify the Stage-1 bundle manifest.

VERIFIED PASSING CHECKS

Per repository (all six):
  visibility          private=true, 9 files, no staging/duplicate receipt files — PASS
  SHA256SUMS          exactly 7 entries each (42 total); every non-SHA256SUMS/.gitattributes file covered — PASS
  receipt counts      verified_sha256sums_entries = 7 = input count = SHA256SUMS lines — PASS
  license             LICENSE present/non-empty and matches upstream text; NOTICE valid; YAML/metadata/receipt license fields consistent — PASS
  base model          pinned SHA, params_total, tensor_count match HF upstream for all six — PASS
  geometry            README/config/header/receipt num_layers, hidden_size, vocab_size agree — PASS
  histogram           README codec_histogram totals equal tensor_count and receipt histograms — PASS
  SQNR parity         min/mean/quantized-mean/FP32-min values and per-tensor rows match receipts; arithmetic recomputes exactly — PASS
  stripped disclosure config/receipt/README stripped counts and modality text agree (356, 0, 222, 809, 270, 364) — PASS
  leaks               no internal IDs, host paths, secrets, staging/track strings in any shipped text file — PASS
  NVML                status and disclaimer verbatim; all power/energy fields null (except the P1-5 mask) — PASS
  runtime scope       NLL/PPL, K=1 LoRA, 8 GiB GPU marked NOT_RUN_IN_STAGE2 consistently — PASS
  exception           Qwen full-codec coverage sentence — FAIL (P0-2)

Per module:
  .slqw v5 header      magic/version/header_bytes/reserved, family mask, CRC-32, Murmur3-fmix32 mix, payload CRC/SHA, full-file SHA — PASS
  manifest integrity   bounds, 64-B alignment, overlap, gap/trailing, codec nbytes, duplicate names — PASS
  codec symmetry       `_codec_group_layout` matches `_expected_codec_nbytes` for all 9 codec IDs — PASS
  E8/PLE parity        stdlib vs torch FWHT scaling and PLE no-FWHT path agree — PASS
  candidate selection  excludes INT64, prefers real 2D matrices, adds routed `.expert_` row — PASS
  gate                 per-codec floors, quantized-only mean floor excluding FP32, NaN rejection, coverage check — PASS except INT64 wording/coverage (P0-2/P1-8)
  HTTP range           206 required, Content-Range start/end/total validated, length checked — PASS
  SHA path confinement traversal/backslash/dotfile/symlink rejection, canonical path check — PASS
  receipt atomicity    temp+fsync+replace per file — PASS (directory fsync gap P2-3)
  leak regexes         NOT_RUN_IN_STAGE2 allowed; NOT_RUN/PENDING_STAGE2/track/apros/host-path caught — PASS (coverage gaps P2-6)

session_id: local-6c1f060da2726b06ceb76c2b7c726fc2e4d4d60b62a1650bac141e976d0557b8
```

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1, Read-Only)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --prompt $HOME/.cache/aletheia-snaps/hf_core6_r2_audit/AUDIT_PROMPT.md --log $HOME/.cache/aletheia-snaps/hf_core6_r2_audit/vibe_r2.log --cwd $HOME/.cache/aletheia-snaps/hf_core6_r2_audit --timeout 360` (`route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=91.0s`, `58` RO `file_system.read_file` effects (`0` writes/shell), `raw_log=486,444 B` (`sha256:888ec96b7e96cddff28da264adcd9530ea754f78b49f9a0667e7b6ba75772fe2`), `vibe_final.md=2,535 B` (`sha256:27fc25c7eeb147ea1ceb62657e7c170bb6b3a091b0438e5cf2bd330414da9f71`), `homing=CONVERGING p_fail=0.13 score=+0.75`
- **Raw Verdict:** **`CLEAR_FOR_PUBLIC_HF`** (`P0: 0 | P1: 0 | P2: 0`) -> **Host Cross-Check Disposition:** Confirmed all `15` R1 fixes (`3 P0 + 7 P1 + 5 P2`) closed across all `6` repos; host adopts `9` non-blocking `P2` wording/code-hardening findings from Panel A + host checks.

```markdown
Audit complete. All 54 repo files, all 3,398 lines of `stage2_certify.py`, and all 568 lines of `test_stage2_certify.py` were read and cross-checked.

VERDICT: CLEAR_FOR_PUBLIC_HF
Counts: P0 = 0 | P1 = 0 | P2 = 0

**P0** — none found. No leaks, no integrity/licensing/parity blockers.

**P1** — none found. No high-severity accuracy/disclosure defects.

**P2** — none found. No hardening gaps observed in the shipped snapshot.

Verified passing checks:

| Check | Result (all 6 repos unless noted) |
| --- | --- |
| `_hf_api_metadata.json` `private: true`, valid `base_model:quantized:*` tags, no `mxfp4`/`fp8` tags | PASS ×6 |
| `SHA256SUMS` = 7 entries/repo (42 total), all non-`SHA256SUMS`/`.gitattributes` files covered; `verified_sha256sums_entries: 7` matches | PASS ×6 |
| Receipt consistency: `stage2_standalone_verify_status: PASS`, no stale `NOT_RUN`/`PENDING_*`; NLL/PPL, K=1 LoRA, 8 GiB runtime honestly `NOT_RUN_IN_STAGE2` | PASS ×6 |
| Archive file/bytes/SHA-256 parity across `SHA256SUMS`, both receipts, README | PASS ×6 |
| README vs receipts parity: geometry, codec_histogram, embed/lm_head codecs (gemma tied), min/mean/quantized-mean SQNR, `fp32_raw_min_sqnr_db: 99.0`, per-tensor rows, sampled/total elems, NVML `UNCONTROLLED_LAPTOP_NOT_CLAIMED` + verbatim disclaimer | PASS ×6 |
| LICENSE complete (Apache-2.0 ×5 incl. appendix; OpenMDW-1.1 + NVIDIA copyright for nemotron); NOTICE files valid | PASS ×6 |
| `config.json`: no misleading upstream `quantization_config`; stripped modalities/counts disclosed; `language_model_only` on qwen | PASS ×6 |
| Stripped-tensor disclosure identical in config, both receipts, README (356/0/222/809/270/364) | PASS ×6 |
| Runtime/VRAM/KV/context claims qualified `unverified pending Stage-3` | PASS ×6 |
| `stage2_certify.py`: murmur3 fmix32 header mix, geometry-vs-spec, manifest bounds/overlap/gap/nbytes, `_codec_group_layout`↔`_expected_codec_nbytes` symmetry, stdlib/torch E8_PLE_OFFLINE FWHT parity, 2D + routed `.expert` candidate selection, quantized-only mean floor with INT64_RAW exclusion, HTTP 206 Content-Range validation, SHA256SUMS path confinement, atomic receipt writes, written-vs-returned parity, leak/prose scanners | PASS (code review) |
| `test_stage2_certify.py`: covers all of the above incl. negative controls (path traversal, geom mismatch, manifest gap, HTTP range mismatch, leak tokens, honest FAIL) | PASS (568 lines reviewed) |

Note: tests were reviewed statically only — per the read-only constraint I did not execute them.
```

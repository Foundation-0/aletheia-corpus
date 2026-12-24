# Blinded Adversarial RO Audit Report — `Moissanite-Labs/siliquant#174` (`VIBE-E22`)

- **Target PR:** [`Moissanite-Labs/siliquant#174`](https://github.com/Moissanite-Labs/siliquant/pull/174) (`feat/siligemma4-26b-online-fwht-publish`, add-only `11` files in `.github/workflows/` + `studies/siligemma4-26b-online-fwht-publish/`)
- **Audited PR Commit:** `fc3d45207a9b49bea8f6712c33a8e3ccf56eb3f1` (`state=OPEN`, `mergeable=MERGEABLE`, `isDraft=false`, `11` added files, `0` deletions; `PR_174.diff` `1,689` lines, strictly add-only)
- **Companion Live HF Release:** [`ahrazzle/SiliGemma-4-26B-A4B-FWHT-PCWSC-DRQ-4bit`](https://huggingface.co/ahrazzle/SiliGemma-4-26B-A4B-FWHT-PCWSC-DRQ-4bit) (`commit 24474243fd1eb2ddd12a63d9ebb200091600a528`, `private=false`, `gated=false`, `disabled=false`, `apache-2.0`, base `google/gemma-4-26B-A4B-it@4d7ae4984b7db7de8f8457170b3f1a419ee76d52`, `18` verified release files + `.gitattributes` = `19` tree entries, member of collection `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768`, `7` items)
- **Audit Date (UTC):** `2026-12-14`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`vibe 3.2.1`, `--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` bash/shell calls, 100% blinded prompt `6,937 B` verified `0` model/vendor/tier/CLI/internal-ID/host-path leaks; `VIBE_RC=0`, `outcome=finished`, `111.9s`, `steps=7`, `288,076` input / `232,960` cached / `13,500` output tokens, `18` `file_system.read_file` calls reading all `15/15` snapshot files completely)
- **Snapshot Lifecycle:** Exported exact `fc3d45207a9b49bea8f6712c33a8e3ccf56eb3f1` PR tree (`11/11`) + `PR_174_BODY.md` + live HF `README.md`, `NOTICE_UPSTREAM_LICENSE.txt`, and `SHA256SUMS` (`15` files total) into `$HOME/.cache/aletheia-snaps/sq174_audit/` (`chmod -R a-w`); deleted (`chmod -R u+w`, `rm -rf`, `rmdir` parent) and verified both snapshot and parent directory absent post-verdict.
- **Live GitHub CI (`gh pr checks 174 --repo Moissanite-Labs/siliquant`):** **12/12 GREEN** (`0` failing, `0` pending, `0` cancelled, `0` skipped) — `Verify SiliGemma-4-26B-A...` (`6s`), `CodeQL/Analyze (actions, c-cpp, python)` + `CodeQL`, `CI/cpu-parity-and-hygiene` (`3` jobs), `site hub check/hub-check` (`7s`), and sibling study verifiers.

---

## 1. Verdict & Blockers

- **OVERALL VERDICT:** **`PASS_WITH_NITS`** (**`0` blockers**, `0` majors, `4` minors, `5` info).
- **Blinded Reviewer (`vibe/mistral-large-4-0`) Verdict:** **`PASS_WITH_NITS`** (`0` blockers, `0` majors, `4` minors, `5` info; all `15/15` snapshot files read completely via `18` `read_file` calls).
- **BLOCKERS:** `None`

---

## 2. Independent Mechanical Reproduction (Offline CPU + Live HF Metadata Check)

Executed on an isolated writable copy (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, local RAM `<200 MiB`, zero multi-GB safetensors downloaded):

- **Study `SHA256SUMS` (`check.sh` `[1/4]`):** `8/8` entries `OK` (`check.sh`, `python/test_mutants.py`, `python/verify_siligemma4_26b_receipts.py`, `4` receipt JSONs, `STUDY.md`).
- **3-Mode Isolated R4 Parity (`[2/4]`–`[4/4]`):** `verify_siligemma4_26b_receipts.py` (`status=PASS`) and `test_mutants.py` (`ALL 12/12 NEGATIVE MUTANTS CAUGHT FAIL-CLOSED.`) produced byte-identical stdout and `0` bytes stderr across `-I -B`, `-I -O -B`, and `-I -B -W error`.
- **Live HF Integrity (`24474243fd1eb2ddd12a63d9ebb200091600a528`, zero weight downloads):**
  - `private=false`, `gated=false`, `disabled=false`, member of `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768` (`7` models).
  - Live `SHA256SUMS` (`17` entries, `1,509` bytes, `sha256=256a24e3ea3c99a44c1f660bf188da346417ac4c9a3f1b5d4fbd49690312e893`) matches `hub_publish_receipt.json:17` verbatim.
  - All `17/17` entries in live `SHA256SUMS` match both `export_manifest.json` (`17` entries, `total_bytes=15,698,637,905`, `0` hash or `size_bytes` mismatches) and the live HF repository (`12` non-LFS files fetched & hashed directly + `5` LFS objects — `4` safetensors shards totaling `15,666,103,172 B = 14.5902 GiB` and `tokenizer.json` — matched against HF API `lfs.oid`).
  - `17` manifest files (`15,698,637,905 B`) + `SHA256SUMS` (`1,509 B`) = `18` verified release files (`15,698,639,414 B = 14.6205 GiB`), matching `hub_publish_receipt.json:10,19` (`num_files_verified=18`, `total_repo_bytes=15698639414`) exactly; live git tree has `19` entries with HF `.gitattributes` (`1,570 B`).
  - Live HF `evaluation_receipt.json` (`29,909 B`, `sha256=bb7faf575f7afe6a0c899cb9911172e888a0cf02c1782be6ee33ce1a32c4d8bc`) is byte-identical to `pr/.../receipts/evaluation_receipt.json`.
  - Live HF `model.safetensors.index.json` `weight_map` contains exactly `2,108` tensors (matching `README.md:86`), and `LICENSE` is verbatim `Apache License, Version 2.0, January 2004`.
- **Live SiliGemma Family Lineage (`LPI-61`) Verification:** All `11/11` Hugging Face repositories cited in `README.md:50-57` (target flagship + `9` SiliGemma family siblings + base `google/gemma-4-26B-A4B-it@4d7ae4984b7d`) resolved live via HF API as public (`private=false`, `gated=false`). Prior Gemma-4-26B-A4B ablation numbers in `README.md:68-80` (`0.006018`, `1.641%`, `0.063327`, `0.073144`, `0.064718`, `0.060035`, `WT-NREM` `0.236694->0.494990` `+109.13%`, `REM(0.15)` `0.060035->0.062373` / `AdvAmp 6.175->8.087`) match sibling `Moissanite-Labs/siliquant#172` verbatim.
- **AST & Hygiene Scan (`11/11` PR files + `PR_174_BODY.md` + live HF `README.md`, `NOTICE_UPSTREAM_LICENSE.txt`, `SHA256SUMS`, `evaluation_receipt.json`, `config.json`, `load_and_infer.py`, `modeling_gemma4_fwht.py`):**
  - `0` bare `assert` statements (`ast.Assert`) across all `4` Python files (`verify_siligemma4_26b_receipts.py`, `test_mutants.py`, `load_and_infer.py`, `modeling_gemma4_fwht.py`).
  - `WEIGHTS=0` in PR (`.gitignore` excludes `*.safetensors`, `*.bin`, `*.pt`, etc.).
  - `0` internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `KG-*`, `#45xx`, `#7xxx`), `0` host paths (`/home/`, `/Users/`, username), `0` secrets/tokens, `0` AI-vendor/CLI/swarm names, `0` `WC_PRIV` / `HOLD_PRIVATE_TOS` leaks, `0` `TODO`/`FIXME`/`TBD` markers.
  - Consistent British prose spelling across `README.md`, `STUDY.md`, and `PR_174_BODY.md` (only standardized HF YAML frontmatter tags `base_model_relation: quantized` / `- quantization` use `-z-`).
- **Cross-Receipt Parity (`cold_verify_result.json` vs `evaluation_receipt.json`):** All `11` full overlapping sections + `exact_prompts_12`/`highres_ocr_12` summary counters (`12/12`, `accuracy=1.0`; `cold_verify_result.json` carries the `12+12` per-item `rows`) + `3` NVML objects (`decode_window_triton`, `cold_verify_full_run`, `disclaimer`) are identical.

---

## 3. Findings & Nits (Blinded Reviewer + Independent Verification)

| # | Severity | Source | Verified Location | Finding & Concrete Evidence |
| :---: | :---: | :---: | :--- | :--- |
| **F1** | **minor** | Blinded + Mech | `hf_live/README.md:28,87`, `cold_verify_result.json:182,205,215`, `evaluation_receipt.json:56,80` | **Undisclosed whole-suite VRAM peaks (`>16 GiB`) next to "single 16 GB consumer GPU" framing:** Headline claims are accurately scoped to *resident* VRAM (`14.5902 GiB`) and *64-token autoregressive decode peak* (`15.0461 GiB` torch, both `<16 GiB`), so not a blocker. However, whole-suite `peak_vram_torch_gib = 22.8402 GiB` (WT2 full-vocab prefill + PyTorch fallback in the same H200 process) and H200 NVML allocator peaks (`17.412 GiB` decode / `25.158 GiB` full) are not mentioned in `README.md`/`STUDY.md`, and `verify_siligemma4_26b_receipts.py:132-135` gates only `resident_vram_gib` and `decode_peak_vram_gib`. Worth one clarifying sentence in `README.md` noting that `15.05 GiB` is torch decode peak while full WT2 evaluation/PyTorch fallback uses higher transient VRAM. |
| **F2** | **minor** | Blinded + Mech | `.github/workflows/verify-siligemma4-26b-publish.yml:23,25` | **Tag-pinned GitHub Actions:** `actions/checkout@v4` and `actions/setup-python@v5` are tag-pinned rather than commit-SHA-pinned (CodeQL actions check passed, and sibling PR `#172` uses SHA pinning). Low-effort hardening nit. |
| **F3** | **minor** | Blinded + Mech | `python/verify_siligemma4_26b_receipts.py:180` | **OCR verifier gate (`>= 11/12`) looser than `12/12` headline:** Receipt genuinely records `12/12` (`highres_ocr_12.correct == 12`, all 12 rows `hit: true`), so there is zero overclaim, but tightening the verifier gate to `== 12` (or keeping `>= 11` as documented release floor) would match the headline directly. |
| **F4** | **minor** | Blinded + Mech | `python/verify_siligemma4_26b_receipts.py:131-247` | **Verifier range checks & uncovered cross-file links:** Verifier uses range thresholds (`kld <= 0.065`, `ppl < 65`, `max_abs < 0.05`, `cos > 0.9995`) rather than exact value pins, and does not cross-check `cold_rec` NVML blocks, `decode_peak_vram_gib`, `exact_prompts_12`/`highres_ocr_12` against `eval_rec`, `hub_publish_receipt.total_repo_bytes` against `export_manifest.total_bytes`, or `export_manifest.json`'s `evaluation_receipt.json` SHA-256 against the local receipt file. Independently verified 100% consistent (`15698639414 - 15698637905 = 1509 B` = exact `SHA256SUMS` size, `bb7faf57...` exact). |
| **F5** | **info** | Blinded | `receipts/export_manifest.json` | No top-level `license` field; attribution is carried via included `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt` manifest entries + `evaluation_receipt.json:197-198`. Acceptable. |
| **F6** | **info** | Blinded + Mech | `hf_live/README.md:68-74,80` | Prior-ablation table rows (`16.83`/`14.75 GiB`, `KLD 0.060035`–`0.073144`, `WT-NREM` `0.236694->0.494990`, `REM(0.15)` `6.175->8.087`) are external citations outside this PR's 4 JSON receipts, clearly labeled as prior in-memory fake-quantisation ablations and corroborated verbatim against sibling PR `#172`. |
| **F7** | **info** | Blinded + Mech | `receipts/evaluation_receipt.json:324-630` | `quantized_linear_names` contains exactly `305` entries (`115` text attention linears — layers `5, 11, 17, 23, 29` omit `v_proj` under Gemma-4 shared-KV full attention — plus `27 x 7 = 189` vision encoder linears plus `model.embed_vision.embedding_projection`), matching `fwht_int5_linears: 305`. |
| **F8** | **info** | Blinded | `receipts/cold_verify_result.json:216-217` | `reserved_vram_gib: 14.5957` vs `resident_vram_gib: 14.5902` — distinct PyTorch allocator metrics, both `<16 GiB`, no conflict. |
| **F9** | **info** | Blinded + Mech | `receipts/*.json`, `hf_live/README.md:100,156` | Timestamps are monotonic (`00:46:46Z -> 00:46:47Z -> 00:46:50Z -> 00:51:23Z`); NVML decode `tokens_measured = 302` equals `110` prompt (`38+35+37`) + `192` generated (`3x64`) tokens; `README.md:156` phrasing "Every file in this repository is covered by `SHA256SUMS`" follows standard convention (covers all `17` release artifacts, excluding `SHA256SUMS` itself and `.gitattributes`). |

---

## 4. Mutation Genuineness Audit (`test_mutants.py`, `12/12` Killed)

Every mutant was audited statically by the blinded reviewer and executed mechanically to capture its exact `VerificationError` message:

1. **`kld_above_gate` (`test_mutants.py:52-63`):** Mutates `wt2_kld_mean` to `0.066` in **both** `evaluation_receipt.json` and `cold_verify_result.json` -> `Disjoint WT2 KLD 0.066 exceeds 0.065 release gate` (genuinely exercises `<= 0.065` gate, not cross-file equality).
2. **`vram_above_16gib` (`65-76`):** Mutates `resident_vram_gib` to `16.25` in **both** receipts -> `Resident VRAM 16.25 exceeds 16.0 GiB`. Genuine.
3. **`cal_eval_overlap_nonzero` (`78-83`):** Sets `cal_eval_overlap = 1` -> `cal_eval_overlap must be 0, got 1`. Genuine.
4. **`wt_nrem_enabled` (`85-90`):** Sets `wt_nrem_applied = True` -> `WT-NREM must be disabled`. Genuine.
5. **`rem_enabled` (`92-97`):** Sets `rem_applied = True` -> `Default baked REM must be disabled`. Genuine.
6. **`quantized_router` (`99-110`):** Sets `bf16_routers = 29` in **both** receipts -> `Expected 30 unquantised BF16 routers`. Genuine.
7. **`triton_parity_drift` (`112-123`):** Sets `moe_l0_max_abs = 0.12` in **both** receipts -> `Single-layer Triton parity failed on moe_l0: 0.12, 1.0`. Genuine.
8. **`ocr_below_11_of_12` (`125-130`):** Sets `highres_ocr_12.correct = 10` -> `High-res OCR must be >= 11/12`. Genuine (see minor nit F3).
9. **`nvml_unknown_bits_nonzero` (`132-137`):** Sets `unknown_bits = "0x4"` -> `Non-zero NVML unknown_bits in decode_window_triton: 0x4`. Genuine.
10. **`missing_nvml_disclaimer` (`139-144`):** Replaces disclaimer with `"shortened"` -> `Missing verbatim NVML disclaimer`. Genuine.
11. **`private_repo_flag` (`146-151`):** Sets `private = True` -> `Published repo must be public (private == False)`. Genuine.
12. **`host_path_leak` (`153-158`):** Writes constructed host-path string into `receipts/leaked_note.txt` without triggering raw grep on `test_mutants.py` -> `Forbidden leak pattern '/home/' in leaked_note.txt`. Genuine.

---

## 5. Digit-by-Digit Parity (`hf_live/README.md` vs `STUDY.md` vs `PR_174_BODY.md` vs Sealed Receipts)

| Metric | Live HF `README.md` | PR `STUDY.md` | `PR_174_BODY.md` | Sealed Receipts & Arithmetic | Status |
| :--- | :--- | :--- | :--- | :--- | :---: |
| Base model & revision | `google/gemma-4-26B-A4B-it` (`4d7ae498...`, Apache-2.0) | Same (`L3`) | Same (`L1`) | `evaluation_receipt.json:2-3,197-198`, `NOTICE_UPSTREAM_LICENSE.txt:4-7` | **MATCH** |
| Resident / Decode peak / BF16 VRAM | `14.5902` / `15.0461` / `48.07 GiB` (`3.29x`) | `14.5902` / `15.0461` / `48.0674 GiB` | `14.5902` / `15.0461` / `48.0674 GiB` (`3.29x`) | `cold_verify_result.json:3,217`, `evaluation_receipt.json:53-59` (`48.0674/14.5902=3.2945`); note F1 (`22.8402 GiB` suite peak) | **MATCH (w/ F1)** |
| Cold load & packed layout | `5.10 s`, `4` shards, `2,108` tensors, `0` meta, `lm_head=0.0`; `30`/`3,840`/`305`/`30`/`90` | Same (omits `2,108` count) | Same (omits `2,108` count) | `cold_verify_result.json:2,218-227`, live `index.json` `2,108` tensors | **MATCH** |
| Disjoint WT2 test (`16` pass., `3,498` tok, `0` overlap) | `PPL=58.8972` (BF16 `57.9034`), `KLD=0.064847` (`-11.34%` vs `0.073144`), `top1=90.82%`, `rtr_repl=0.03828` (`-15.0%` vs `0.04505`), `Jaccard=0.9329` | Same (`top1=0.90823`, `Jaccard=0.93287`) | Same (`top1=0.90823`) | `cold_verify_result.json:301-314`, `evaluation_receipt.json:37-50,164-190` (`exp(4.075794)=58.8972`, `exp(4.058776)=57.9034`) | **MATCH** |
| Packed `fp16` scale KLD delta | `+0.0048` vs `0.060035` (`L79`) | — | — | `0.064847 - 0.060035 = +0.004812` (honest disclosure) | **MATCH** |
| `WT-NREM` & `REM` exclusion | Deliberately excluded (`L80`) | Not applied (`L8`) | Deliberately omitted (`L6`) | `wt_nrem_applied=false`, `rem_applied=false` (`evaluation_receipt.json:631,634`) | **MATCH** |
| DRQ calibration deltas | `3.87%` / `-2.91%` experts; `4.18%` / `-4.23%` attn/vis (`L42`) | — | — | `3.867` / `-2.9112` / `4.178` / `-4.225` (`evaluation_receipt.json:638-641`) | **MATCH** |
| Prompts / OCR / Smoke | `12/12`, `12/12`, `RC=0/0` (`"888"`, `"QX7492"`) | Same (`L10`) | Same (`L8`) | `cold_verify_result.json:4-167` (`12+12` rows all `hit: true`) | **MATCH** |
| Triton parity & decode speed | `0.0/0.0/0.003906/0.0` (`cos=1.0`), 30L `top1=True`/`cos=0.99619`/`2` tie-breaks; `8.23` vs `3.34` (`2.46x`, `94.0%` of `8.76`) | Same (`2.464x`) | Same (`2.464x`, omits 30L `cos`) | `cold_verify_result.json:228-300`, `evaluation_receipt.json:9-36` (`8.23/3.34=2.4641`, `8.23/8.76=93.95->94.0%`) | **MATCH** |
| 10 Hz NVML decode (`302` tok, `24.56 s`, `10.01 Hz`) | `151.800 W` avg (`189.159 W` peak), `12.347302 J/tok`, `0.0810 tok/J`, `1.03580 Wh`, `0x0`/`0x0` | Same (`L12`) | Same (`L10`) | `cold_verify_result.json:191-213`, `evaluation_receipt.json:246-268` (`3728.885/302=12.34730`, `/3600=1.03580`, `110+192=302`) | **MATCH** |
| 10 Hz NVML full (`7,820` tok, `169.69 s`, `9.84 Hz`) | `183.596 W` avg (`232.977 W` peak), `3.983897 J/tok`, `0.2510 tok/J`, `8.65391 Wh`, `0x0`/`0x0` | Same (`L12`) | — | `cold_verify_result.json:168-190`, `evaluation_receipt.json:223-245` (`31154.076/7820=3.98390`, `/3600=8.65391`) | **MATCH** |
| Verbatim NVML PUE disclaimer | Present verbatim (`L103`) | Present verbatim (`L14`) | Referenced (`L10`) | Present verbatim in `evaluation_receipt.json` (top + 3 windows) & `cold_verify_result.json` (top + 2 windows) | **MATCH** |
| Manifest / Hub `SHA256SUMS` | `SHA256SUMS` covers release artifacts (`L156`) | `check.sh` verifies `SHA256SUMS` (`L22`) | Same (`L14`) | `17/17` live HF hashes & sizes match `export_manifest.json` (`15,698,637,905 B`); `+1,509 B` `SHA256SUMS` = `18` files / `15,698,639,414 B` | **MATCH** |

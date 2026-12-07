# Blinded External Auditor Critiques — 6 Private Core-8F `.slqw v5` HF Repos & `stage2_certify.py` (`SOP-13` / `SOP-24`, R1)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `profiles/council-router.md` / `H4` Strict Zero-Claude Pareto Tier-P1 Panel (`0` Claude models, `0` Gemini external auditors, `$0.00` metadata-only / `WEIGHTS=0` / `0` public flips)
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_PASS` (`0` model/vendor/tier/CLI/prior-verdict tokens in `AUDIT_PROMPT.md` `sha256:6b5d07579f6e3ed6f5699df8846b5117d33fec06a6580ab244a496f12c`)
- **Target Snapshot:** Isolated metadata-only snapshot of all `6` private `ahrazzle/*-v2` / `siliqwen4-v2-b2pro` HF repos (`42` text/JSON/MD files + `6` `_hf_api_metadata.json` files) + `stage2_certify.py` (`526abaab`, `2,982` lines) at `$HOME/.cache/aletheia-snaps/hf_core6_r1_audit/`, deleted post-verdict (`SNAP_GONE=1`). Output host prefix normalized to `$HOME` for `audit-check` hygiene.

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --prompt $HOME/.cache/aletheia-snaps/hf_core6_r1_audit/AUDIT_PROMPT.md --log $HOME/.cache/aletheia-snaps/hf_core6_r1_audit/hermes_r1.log --cwd $HOME/.cache/aletheia-snaps/hf_core6_r1_audit --timeout 600` (`route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=167.0s`, `log=14,175 B` (`sha256:d39832b897ddcc7712fa4bf6f609a94c89481c141e2d9484bd7a68d774702c19`), `homing=CONVERGING p_fail=0.15 score=+0.71`
- **Raw Verdict:** **`BLOCK_PUBLIC_HF`** (`P0: 3 | P1: 7 | P2: 9`)

```text
AUDIT — $HOME/.cache/aletheia-snaps/hf_core6_r1_audit
Read-only. 43 files read (6 repos x 7 + stage2_certify.py L1-2982 + AUDIT_PROMPT.md). No writes, no shell, no network.

VERDICT: BLOCK_PUBLIC_HF
Counts: P0 = 3 | P1 = 7 | P2 = 9

===============================================================
P0 — BLOCKING
===============================================================
P0-1 Staging-repo reference shipped in public receipt (qwen)
  siliqwen4-v2-b2pro/stage2_verify_receipt.json
    L34 "pulled_from_staging_repo": "ahrazzle/siliqwen4-v2-b2pro-staging"
    L64 "staging_revision": "4e4d188dd9780adfce4ae095b917921080586774"
  File is listed in _hf_api_metadata.json L69 and hashed in SHA256SUMS L5,
  so it ships verbatim. Direct hit on criterion 2. No equivalent in the other 5.

P0-2 Every repo publishes a stale stage-2 status that contradicts its own PASS receipt
  siligptoss-20b-v2/verification_receipt.json:54   stage2_standalone_verify_status = "NOT_RUN"
  silimistral-24b-v2/verification_receipt.json:54  = "NOT_RUN"
  silinemotron35-30b-v2/...:54                     = "NOT_RUN"
  silimuse-30b-v2/...:54                           = "NOT_RUN"
  siligemma4-31b-v2/...:54                         = "NOT_RUN"
  siliqwen4-v2-b2pro/...:54                        = "PENDING_STAGE2"
  Same commit also contains stage2_sqnr_receipt.json (status PASS, L72 / L69 / L69 /
  L72 / L72) and stage2_verify_receipt.json (L65 PASS); both files are hashed in
  SHA256SUMS. Contradictory status pair is publicly visible.
  Root cause in code: run_stage2_certify never rewrites or gates on the Stage-1
  receipt's stage-2 field (stage2_certify.py L2782-2790 read it, L2897-2904 rewrite
  only README/receipt/SHA256SUMS).

P0-3 No LICENSE text file in any of the 6 repos; nemotron card falsely claims verbatim retention
  _hf_api_metadata.json "siblings" for all 6 shows exactly 8 files — no LICENSE
  (gptoss L54-87, mistral L52-85, nemotron L45-78, muse L43-76, gemma L43-76, qwen L43-76).
  Apache-2.0 §4(a) requires a copy of the License with the distribution; OpenMDW-1.1
  requires license text + attribution. Each repo ships only a 3-line URL pointer
  (NOTICE_UPSTREAM_LICENSE.txt, all 6, L1-3).
  silinemotron35-30b-v2/README.md:18 asserts "retains upstream OpenMDW-1.1 license
  verbatim" — no verbatim license text exists anywhere in the repo. False statement.
  Also unverified: every license_link uses /blob/<sha>/LICENSE (e.g. gptoss README:3);
  if upstream has no LICENSE at that path the card link 404s.

===============================================================
P1 — HIGH
===============================================================
P1-1 config.json mislabels the quantization actually shipped (2 repos)
  siligptoss-20b-v2/config.json: "quantization_config":{"quant_method":"mxfp4", ...}
    -> _hf_api_metadata.json:18 publishes UI tag "mxfp4"
  silimistral-24b-v2/config.json: "quant_method":"fp8" (activation_scheme static)
    -> _hf_api_metadata.json:18 publishes UI tag "fp8"
  Both cards certify E8_H64 / D4_SHIFT256_H64 (README:27) and the stage-2 receipts
  list zero FP8-codec tensors; gptoss histogram is D4 1608 / E8 97 / FP32 193 / MXFP8 1.
  The upstream's quant config was copied through unchanged. Public tags contradict
  the certified archive. (gemma/muse/qwen metadata "config" shows no quantization_config.)

P1-2 Multimodal architectures declared, vision/audio tensors stripped, not disclosed
  mistral config.json: Mistral3ForConditionalGeneration + vision_config(pixtral) +
  image_token_index 10; receipt L55 stripped_tensors=222
  gemma  config.json: Gemma4ForConditionalGeneration + image_token_id 258880 /
  audio_token_id 258881; receipt L55 stripped_tensors=356
  muse   config.json: MuseGlimmerForConditionalGeneration + image_token_id 200092;
  receipt L55 stripped_tensors=809
  qwen   config.json: "language_model_only":false + image_token_id 248056;
  receipt L55 stripped_tensors=364
  No card in those 4 repos mentions the strip; a stock loader will look for tensors
  that do not exist. Card-vs-config parity failure (criterion 3).

P1-3 Certification breadth is far too narrow to support the card's framing
  stage2_certify.py L1885-1931: _select_sqnr_candidates takes exactly one tensor per
  codec and ranks by ascending numel (L1905-1907, L1916), so the certified sample is
  biased to the smallest, least representative tensor. Observed:
    qwen D4_SHIFT256_H64 -> layers.0.mlp.shared_expert_gate.weight 1x2048 (2048 elems
      out of 20,808 D4 tensors) = 9.9503 dB, which sets the published "min SQNR"
    gptoss D4 -> layers.6.mlp.experts.down_proj_bias 32x2880 (a bias, not a weight)
    FP32_RAW -> a 1-element scalar in 4 repos => 99.0000 dB, which alone lifts the
      published mean above the "mean floor"
  stage2_certify.py L1616-1665: sampling is first / middle / last contiguous row slabs
  only — interior rows of a 5376x21504 weight are never tested.
  stage2_certify.py L2489-2490: "mean floor" = mean of per-tensor floors
  ((14+20+60+8)/4 = 25.5, (6+20+60+8)/4 = 23.5, (14+60+8+14)/4 = 24.0), not a designed
  threshold; with a 99 dB constant contributed by the scalar it is trivially satisfied.
  Result: 4 tensors, <= ~262k elems each, standing in for 627-21,502 tensors.

P1-4 Leak scanner cannot detect the defects that are actually present
  stage2_certify.py L111-121 (_RX_INTERNAL_ID), L106-110 (_RX_LEAK_PATH_OR_SECRET),
  L2701-2722 (scan), L2906 (invoked pre-push).
  Not matched: NOT_RUN, PENDING_STAGE2, "-staging", "pulled_from_staging_repo",
  "staging_revision", "budget_usd_exact", "apros_external_writing_gate",
  "delivery_mode", "HF_JOB_ID", "Slqw4NativeRuntime".
  Proof by counterexample: it ran on qwen's out_dir and reported
  {"leaks":0,"internal_ids":0} while stage2_verify_receipt.json L34/L64 held staging
  identifiers. No host-path or secret leaks were found in the 43 files read (clean).

P1-5 Card runtime claims with no evidence, on hardware different from the claim
  All 6 READMEs, e.g. gptoss:17 and stage2_certify.py L2654 (hardcoded for every
  family): "built for 8 GiB Ampere GPUs and 31 GiB host memory" + frontmatter tag
  "8gb-vram" (README:12) + "Target context / KV mode ... / nvfp4" (README:28).
  Packing receipts record cuda_guard.compute_capability "12.0" (Blackwell), so no
  Ampere evidence exists; no run at all was performed on the deployment target.
  qwen README:17 additionally asserts "L2_plus_tiered PLE page permutation with
  R^2_adj >= 0.30 centroid gate" — no receipt measures R^2_adj.
  NLL/PPL and K=1 are honestly marked NOT_RUN_IN_STAGE2 (README:54) — good — but the
  hardware/fit/quality claims above are stated as fact.

P1-6 Archive geometry is asserted, never verified
  stage2_certify.py L724-726 extracts num_layers / hidden_size / vocab_size from the
  v5 header; nothing in _verify_slqw_manifest_integrity (L1558-1613) or
  run_stage2_certify (L2779-2841) compares them to spec or manifest. The card renders
  spec constants directly (L2663), so "Layers / Hidden / Vocab" is a constant, not a
  measurement. (Values do match config/receipt architecture in all 6 repos — but by
  construction, not by check.)

P1-7 Qwen provenance is materially weaker than the other 5
  siliqwen4-v2-b2pro/README.md:54 — no receipt SHA-256, no per-tensor table, no codec
  coverage statement, no mean floor. siliqwen4-v2-b2pro/stage2_verify_receipt.json
  also lacks archive_file, archive_bytes, base_model, base_model_sha, repo_id,
  error_code, failure_reason, duration_s (present in the other 5), yet declares the
  same schema string "track2b.stage2_verify_receipt.v4" (L36) and a stage2_mode
  "cpu_verify_sqnr_promote" (L63) that stage2_certify.py never emits (L2849 emits
  "cpu_verify_sqnr_certify"). Numbers themselves agree (9.9503/39.6028 vs "9.95"/"39.60").

===============================================================
P2 — MEDIUM/LOW
===============================================================
P2-1 HTTP 206 handling does not validate the returned range
  stage2_certify.py L1948-1976: requires status==206 and len(raw)==want, checks only
  the total from Content-Range — never that Content-Range start/end equal the request.
  A shifted same-length response is accepted. L2022-2025 silently returns None on
  URLError/Track2BError, quietly degrading the "0 full-shard disk usage" path to a
  multi-GB hf_hub_download (L2289-2306) with no receipt flag.
P2-2 SHA256SUMS/receipt update logic is self-referential
  L2792-2812 requires only ">= 5 entries incl. verification_receipt.json and <archive>";
  a canonical file set (config.json, NOTICE, README) is not enforced, and the file is
  then fully regenerated from whatever is on disk (L2897-2904), so a substituted file
  simply receives a fresh valid digest. verified_sha256sums_entries is recorded before
  the new receipt exists (L2863) and can never cover it.
  L2795-2805 also feeds SHA256SUMS filenames into _sha256_file_streaming via
  `out_resolved / fn` with no root confinement ("../.." entry would be opened).
P2-3 On-disk receipt != returned object
  L2876-2878 writes and hashes rec_bytes, then L2946-2948 appends receipt_sha256,
  hygiene, hub_upload to the returned dict only. Any consumer trusting stdout gets
  fields the shipped receipt does not contain.
P2-4 Manifest completeness not proven
  L1601-1605 checks ordering/overlap and bounds only; uncovered payload gaps are never
  rejected and sum(nbytes) is not compared to payload_bytes. v5 header words
  unpacked[26]/[27] are decoded and never validated zero (L686), unlike the reserved
  blocks at L666/L673.
P2-5 Contract mismatch v4 vs v5
  read_and_verify_slqw accepts version 4 (L661), but _verify_slqw_manifest_integrity
  hard-requires 5 (L1559-1565) — every v4 archive fails Stage-2 with
  STAGE2_ARCHIVE_MISMATCH. Fail-closed, but undocumented.
P2-6 Dequantizer parity is never exercised
  Torch and stdlib paths (L1053-1297 vs L1299-1511) are mathematically equivalent on
  inspection (FWHT 1/8 vs 1/sqrt(64); E8 lattice, D4/D4* unpacking, MXFP8 UE8M0,
  FP8 block scale + row_offset all match), but no self-check compares them, and all
  6 receipts record backend "torch_cpu" — the stdlib path has zero evidence.
  NVFP4/MXFP4 decode exists only in the torch path and has no CODEC_ID (L67-77), so it
  can never apply to an archive.
P2-7 Card codec row is incomplete / inaccurate for dense models
  mistral:27, gemma:27, muse:27 print a "MoE" codec for models with num_experts=0; all
  4 MXFP8 archives (gptoss/mistral/muse/gemma/qwen) use MXFP8_G32 for embed_tokens
  (histogram MXFP8_G32:1) which the codec row omits (it does appear in the SQNR table).
P2-8 Energy status tag contradicts its own hardware record
  All 6 verification_receipt.json:43 say UNCONTROLLED_LAPTOP_NOT_CLAIMED while
  cuda_guard.total_vram_bytes = 102,038,896,640 (95 GiB, RTX Pro 6000 per spec
  hf_job_flavor). The verbatim disclaimer (README:50, verbatim match to
  ENERGY_DISCLAIMER_VERBATIM L100-103) and all-null NVML fields are correct and honest.
P2-9 HF relation tags inconsistent
  gptoss:16 / mistral:16 use "base_model:quantized"; nemotron:16, gemma:16, muse:16,
  qwen:16 use "base_model:finetune" for the same quantize-only derivation.
  gemma/README.md:2 also sets license apache-2.0 with no license_name or use-policy
  passthrough — confirm against the actual Gemma terms before publishing.

===============================================================
CONSISTENCY THAT PASSES (checked, no defect)
===============================================================
- Archive SHA-256 agrees across README / verification_receipt / stage2 receipt /
  _hf_api_metadata siblings for all 6 (e.g. gptoss 84fb35ec…, qwen 077a4097…).
- Archive bytes match siblings exactly (6304412608, 7468934848, 8828064384,
  8770051200, 7774921920, 15687935296); all sizes are consistent with the claimed bpw.
- Card min/mean SQNR and every table row reproduce the receipt to 4/6 dp (gptoss
  10.5590/39.7680; mistral 9.5871/39.5382; nemotron 9.9361/36.1736; muse 9.8396/39.6008;
  gemma 7.1843/37.1036; qwen 9.95/39.60).
- Floors in code exactly match the spec: L81-89 D4_4D4STAR 6.0, D4_SHIFT256_H128 8.0,
  D4_SHIFT256_H64 8.0, E8_PLE 14.0, E8 14.0, MXFP8 20.0, FP32 60.0; per-repo published
  floors (8.0/25.5, 8.0/25.5, 8.0/24.0, 8.0/25.5, 6.0/23.5, 8.0/25.5) recompute correctly.
- SQNR math is sound: 10*log10(sum(ref^2)/sum(err^2)) in float64, RMSE over numel,
  99.0 cap only on exact zero error, non-finite rejected (L2333-2340, L2360-2373).
- Gate is fail-closed on missing codecs, INT64_RAW exclusion is explicit, counts are
  cross-checked against per_tensor (L2423-2526). Nemotron's 3-codec histogram makes its
  "all active archive codecs" wording correct (MXFP8 genuinely absent).
- No host paths, tokens, or secrets in any of the 43 files. No "NOT_RUN" (bare) strings;
  "NOT_RUN_IN_STAGE2" is an honest deferral, not a stale status.
- NLL/PPL and K=1 are never fabricated; NVML absence + verbatim disclaimer are correct.

RESIDUAL RISK / LIMITATION OF THIS AUDIT
  gemma, muse and qwen config.json are single-line files of 3618/3743/3011 bytes; the
  reader truncated each at ~2 KB, so the tails (tie_word_embeddings, trailing
  quantization_config, sili_vertical_* block, vision_config) were not inspectable.
  P1-1 for those three repos is therefore inferred from the API metadata "config"
  echo (which does surface quantization_config when present) and should be confirmed
  with a byte-complete read. SHA-256 digests were compared between documents, never
  recomputed (no shell permitted).

RECOMMENDATION: BLOCK_PUBLIC_HF
  Minimum to clear: remove staging fields (P0-1), rewrite/repair all six
  verification_receipt.json stage-2 fields (P0-2), ship upstream LICENSE text and drop
  the false "verbatim" claim (P0-3); then fix config quantization labels and stripped
  vision/audio declarations, widen SQNR sampling beyond 4 smallest tensors, extend the
  leak regexes, and either substantiate or soften the 8 GiB/Ampere, nvfp4-KV and
  R^2_adj claims.

session_id: local-308a147073650e7a7d5c283576eea1276e9713ef909055f8c0a0bbeb810daf02
```

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1, Read-Only)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --prompt $HOME/.cache/aletheia-snaps/hf_core6_r1_audit/AUDIT_PROMPT.md --log $HOME/.cache/aletheia-snaps/hf_core6_r1_audit/vibe_r1.log --cwd $HOME/.cache/aletheia-snaps/hf_core6_r1_audit --timeout 360` (`--enabled-tools read_file`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=93.2s`, `54` RO `file_system.read_file` effects (`0` writes/shell), `log=392,970 B`, `vibe_final.md=3,948 B` (`sha256:226cd315316fe927e0c169d01e4ce8b5b41658eec4f9f81f0ebce8650281748e`), `homing=ORBITING p_fail=0.22 score=+0.57`
- **Raw Verdict:** **`BLOCK_PUBLIC_HF`** (`P0: 0 | P1: 9 | P2: 4`)

```markdown
# Audit Findings — `$HOME/.cache/aletheia-snaps/hf_core6_r1_audit`

All 49 files read (6 repos × 8 files + `stage2_certify.py` in 6 slices). Read-only; nothing modified.

## Criterion 1 — License & attribution
- All 6 README frontmatter + `NOTICE_UPSTREAM_LICENSE.txt` + `_hf_api_metadata.json` card_data are consistent: gpt-oss/Devstral/Muse/Gemma-4/Qwen4 = `apache-2.0`, Nemotron = `license: other` + `license_name: openmdw-1.1`, all with pinned-commit `license_link`. No `LICENSE` text file ships in any repo (link-only; acceptable on HF for Apache-2.0).
- **P1** — `silinemotron35-30b-v2/README.md:15` claims "retains upstream OpenMDW-1.1 license verbatim" but no LICENSE text is present; OpenMDW-1.1 obligations should be satisfied by shipping the license text. Misleading claim.

## Criterion 2 — Internal identifiers / stale strings
- **P1** — all 6 `verification_receipt.json` carry stale `"stage2_standalone_verify_status": "NOT_RUN"` (siligptoss-20b-v2:47, silimistral-24b-v2:47, silinemotron35-30b-v2:47, silimuse-30b-v2:47, siligemma4-31b-v2:47, siliqwen4-v2-b2pro:47 = `"PENDING_STAGE2"`), contradicting the shipped Stage-2 PASS receipts.
- **P1** — `siliqwen4-v2-b2pro/stage2_verify_receipt.json:36,52`: `"pulled_from_staging_repo": "ahrazzle/siliqwen4-v2-b2pro-staging"` and `staging_revision` — staging repo reference in a public artifact.
- **P2** — internal workflow strings in all 6 receipts: `apros_external_writing_gate`, `delivery_mode: stage1_direct_private_target` / `stage1_plus_stage2_promote`, `budget_usd_exact` (e.g. `"827/200"`), schema `track2b.stage2_verify_receipt.v4`, plus `cuda_guard` host details (`cuda:0`, VRAM bytes). No secrets, tokens, or `/home/` paths found.

## Criterion 3 — Card/receipt/config parity
- Archive sizes, SHA-256s, layers/hidden/vocab, codec claims, SQNR min/mean and per-tensor tables match across README ↔ stage2 receipt ↔ `verification_receipt.json` ↔ `config.json` ↔ `SHA256SUMS` ↔ `_hf_api_metadata.json` for all 6 repos. `quantization_config`, `tie_word_embeddings`, `sili_vertical_*` present in every config. `verified_sha256sums_entries: 5` consistently matches the 6-line SHA256SUMS (archive hashed via header). No defects beyond the stale-status items above.

## Criterion 4 — `stage2_certify.py` soundness
- Floors correct at L89–97 (`D4_4D4STAR_H64=6`, `D4_SHIFT256_H64=8`, `E8_H64=14`, `MXFP8_G32=20`, `FP32_RAW=60`); `.slqw v5` header/CRC-32/SHA-256 fail-closed; HTTP range reader enforces `206`, Content-Range total ≤ 64 GiB, exact byte length (L1975–2005); stdlib vs torch FWHT parity consistent (1/√64 both paths); SQNR in float64 with 99 dB zero-error cap; SHA256SUMS regenerated atomically.
- **P2** — leak scanner (`scan_dir_no_internal_ids_or_leaks`, L2681) regex `_RX_INTERNAL_ID` does not match `track2b`, `apros`, `PENDING_STAGE2`, `NOT_RUN`, or `-staging` strings — the exact leaks present in the receipts would pass the scanner.
- **P2** — `_select_sqnr_candidates` (L1906) checks only 4 tensors/codec via `strided_first_mid_last` row slices — first/mid/last rows only; middle distribution unmeasured (disclosed in receipts).

## Criterion 5 — Honest scope
- All READMEs and receipts clearly mark NLL/PPL and K=1 as `NOT_RUN_IN_STAGE2` and energy as `UNCONTROLLED_LAPTOP_NOT_CLAIMED` with the verbatim disclaimer. No overclaiming. Clean.

## Summary
| Severity | Count | Items |
| --- | --- | --- |
| P0 | 0 | — |
| P1 | 9 | 6× stale `NOT_RUN` + 1× `PENDING_STAGE2` + 1× staging repo ref + 1× OpenMDW "verbatim" claim |
| P2 | 4 | internal workflow/budget strings in receipts, scanner regex blind spot, strided-sampling blind spot, host `cuda_guard` details |

**Recommendation: BLOCK_PUBLIC_HF** — scrub stale stage-status strings, the staging repo reference, and internal workflow/budget fields from the six receipts before any public release; ship OpenMDW-1.1 license text for the Nemotron repo.
```

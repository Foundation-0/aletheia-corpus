# Blinded External Auditor Critiques — Track 2B `.slqw v5` + `A1..A4` + HF Jobs Runner (R6 Delta)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `profiles/council-router.md` / `H4` Strict Zero-Claude / Pareto Tier-P1 Panel (`select_pareto_model.py --task delta_audit --domain rl_ml --private --count 2 --json`; `0` Claude models, `0` Gemini external auditors, `0` `opencode-go`/`grok`, `$0.00` pre-spend audit only)
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_CLEAN=1` (`0` auditor model/vendor/tier/CLI/host tokens in `PROMPT_BLIND_R6.md`, `5,366 B`, and `R5_BLINDED_FINDINGS.md`, `1,952 B`)
- **Target Snapshot:** `Moissanite-Labs/sili-vertical` `feat/track2b-v5-adapters @ 7471182ffb2bc024ed3f28508b47710bf6b2a519` (delta `bb3be76c..7471182f` archived read-only via `git archive`; `repos/sili-vertical` untouched on `main @ d092a47bb4f4dd3ab76f980815afc452d8e2fa96`) + `$HOME/Projects/expedition/scratch/track2b_v2/` + `TRACK2B_R6_FIX_RECEIPT.md` (`7aa83b04`) + `22` rendered HF model cards (`10` Stage-1 + `1` Stage-2 per packer, `chmod -R a-w`, deleted post-verdict `SNAP_GONE=1`)
- **Sanitization Note:** Verbatim auditor outputs preserved below with any host home path redacted to `$HOME` for leak-free archival.

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1 Eastern, Off-Peak)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480 --cwd ...` (`route=PASS h4=PASS`, RO snapshot `chmod -R a-w`)
- **Telemetry:** `rc=0`, `elapsed=227.8s`, `log=10,528 B`, `homing=ORBITING p_fail=0.25 score=+0.51 (0.3ms)`
- **Raw Verdict:** **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 | P1: 0 | P2: 3`)

```text
Read-only audit complete. No shell, no writes, no live jobs.

VERDICT: CLEAR_FOR_LIVE_SPEND

COUNTS: P0: 0 | P1: 0 | P2: 3

(Three P2s are non-blocking: they are residual-risk / claim-accuracy items, not spend-or-corruption gates. If your bar is "zero P2s on a promotion path", the first two are policy decisions you may want to accept explicitly before the $39.61 batch.)

CLOSURE_CHECK:

P1-1 — CLOSED (for the three R5 mechanisms; one residual documented as P2-1)
  a) Histogram now reaches the gate unconditionally: v5_hf_packer.py:3224-3262 builds `required_codecs` from `codec_histogram` (INT64 skipped at 3246-3247, zero counts at 3243-3244, unknown codec fails 3248-3254, empty/INT64-only fails 3256-3262), and 3368-3386 fails on `missing_codecs`. Wired at 5203 (verify), 5215-5221 (gate), 5253-5264 (card). Card path independently fail-closes: 3419-3429 (`CARD_UNVERIFIED_STAGE2_CLAIM`). Converged identical: 2881-2899, 2968-2976, 3003-3008.
  b) >4M tensors no longer dropped: `_select_sqnr_candidates` never filters on numel (4599 filters INT64 only; 4606 `over_cap` is a *sort* key), and 4617-4620 guarantees one representative per active codec before `eff_max = max(max_tensors, len(chosen))` at 4622, so `max_sqnr_tensors` can never truncate a codec. Slice machinery 3649-3719, 3722-3806, 3809-3974; ref-side slices 2385-2406, 2511-2540, 2833-2890, 2983-3011, 2665-2672. Converged parity: 3955-4002, 3204-3255, 3258-3468.
  c) Single-shard lock removed: greedy multi-shard cover over `weight_map` 4806-4830, per-shard fetch plan 4853-4863, one-at-a-time eviction in `finally:` 4883-4886, missing ref hard-fails 4897-4901. Corrupt >4M in shard-B is caught and target is not promoted while staging is preserved (test 2581-2609; teardown 5344-5353).
  Gate is bypassable only if both `codec_histogram` and `sqnr_verify["codec_histogram"]` are None (3224); no such call path exists — `manifest_integrity["codec_histogram"]` is always produced (4540-4566, 4576-4582) and would KeyError loudly at 5203 if absent.

P2-1 — CLOSED. 5073-5101 creates `out_dir`, atomically writes schema-valid `stage2_verify_receipt.json` with `status="FAIL"`, `error_code=STAGE2_SQNR_REQUIRED_FOR_PROMOTION`, `sqnr_gate.status="FAIL"`, `hub_upload.uploaded=False`, then raises. Converged 4375-4403.

P2-2 — CLOSED. v5:5466-5502 accepts nested `status.stage` and string `status` (5483-5488), and when `expected_name` is set requires `isinstance(r_name,str) and r_name.strip()==expected_name`, rejecting None/empty (5491-5496). `parse_hf_job_stage` handles both shapes (5419-5425). Converged 4716-4752 / 4670-4676. Residual trade-off (not a finding): the now-exact name match means a *renamed* orphan is no longer cancelled, so a submit-timeout can leak one paid job; that is the intended fail-safe direction given the prior collateral-cancel risk.

P2-3 — CLOSED. `verification_receipt.json` is unconditionally required as a regular non-symlink file (5152-5158), all four anchors are checked (5160-5164), and both the receipt and the archive must be present in `SHA256SUMS` (5169-5186). The old `if s1_rec_path.is_file():` and the bare `>=5` are deleted (diff 1660-1708). Converged 4443-4477.

P2-4 — CLOSED. `compute_cost_summary` (1085-1153) now emits `items`, `tier_headroom_usd_exact`, `hard_cap_headroom_usd_exact`, `timeout_inclusive_pricing`, `unpriced_buffer_usd`, `tier_cap_usd`, `budget_cap_usd`, `hard_cap_usd` identically to `converged_v2_registry.py:908-980` and `converged_v2_packer.py:251-306`; all 22 aggregate keys and all 9 per-item keys match. Numeric recomputation from the plan's own item values confirms `3961/100` (Full-10), `5997/200` (Core-8F), `5007/200` (reuse), `h200=0`, `cpu-basic=1`, `rtx=72/5`, headrooms `0` / `1/200` / `6003/200` / `2039/100`, cents `3961` / `2999` / `2504`.

FINDINGS:

P2-1 (residual coverage of >4M tensors — narrower than the receipt's wording implies)
  File: sili_vertical/src/sili_vertical/v5_hf_packer.py:3668-3719 (budget at 3688-3692), consumed at 4684-4690/4936-4941; mirrored at track2b_v2/converged_v2_packer.py:3204-3255. Regression test: tests/test_sili_vertical.py:2591-2609.
  Mechanism: `target_sample_elems=262_144` caps sampling at three row windows. For the R6 fixture (16000x256) that is 1,024 rows (6.4%); for the real Qwen4 `embed_tokens` (248,320x2,048 per the rendered card) it is 128 rows / 262,144 elems = 0.0515% of 508,559,360. Both R6 tests corrupt *every* row (`_r6_mx_corrupt_row * _r6_emb_rows`, test:2518/2534; torch test:3623/3635), the one case sampling always catches. A corruption confined to an unsampled band (e.g. rows 5,000-6,000, a partial re-quantize, or a row-range splice) still yields PASS and promotion. Deterministic and disclosed via `sampling_mode`/`sampled_elems` (4936-4941), so this is an accepted-risk gap, not a hidden one — but "corrupted >4M MXFP8 is caught" is only true for non-localized corruption.
  Minimal fix: add a regression test with corruption confined to rows outside all three windows and either (a) assert-and-document the pass in the receipt, or (b) raise `max_sqnr_elems`-derived sampling to full 4M elems (16 MB FP32 per tensor) for tensors ≤ ~64M elems, keeping strided sampling only for the 500M-class `embed_tokens`/`lm_head`.

P2-2 (codec coverage is self-referential; no independent expected-tensor-set check)
  File: v5_hf_packer.py:3224-3262 (required set from the archive's own histogram), 4540-4566/4576-4582 (histogram and `tensor_count` derived from the same manifest), 4215-4223/4349-4353 (`total_params_packed` only reported). Converged: 2881-2899, 3940-3952.
  Mechanism: the gate proves "every codec this archive claims to use was checked", not "every tensor the spec requires is in the archive". An archive that omits `embed_tokens`/`lm_head` (or is built from an incomplete upstream shard set) yields a smaller histogram, passes coverage 3368-3386, and promotes. Payload CRC and per-tensor `nbytes(shape)` (4558-4563) catch *truncation* of present entries but not *absence*. No spec-level expected tensor/param assertion exists on either side.
  Minimal fix: in `_verify_slqw_manifest_integrity`, cross-check `len(tensors_list)`/sum of shapes against a per-spec expected param count (or require `{spec.codec_sensitive, spec.codec_mlp, spec.codec_moe, spec.codec_lm_head, "MXFP8_G32", "FP32_RAW"}` minus genuinely-absent classes ⊆ codec_hist), and fail with a new `STAGE2_MANIFEST_INCOMPLETE`.

P2-3 (receipt claim "at most 1 shard resident" is narrower than stated)
  File: v5_hf_packer.py:4845-4849 (`_fetch_remote_aux` downloads an aux shard mid-iteration), 2122-2136 (`prefetched_raw` retains aux bytes across shards), 4883-4889; receipt TRACK2B_R6_FIX_RECEIPT.md:15; test evidence tests/test_sili_vertical.py:2569-2576, 2600, 2629.
  Mechanism: `max_resident_shards <= 1` is asserted only on a fixture with no cross-shard companion scales. When an F8/U8 companion lives in another shard, the primary shard is resident while the aux shard is fetched (2 `.safetensors` files in cache momentarily), and `prefetched_raw` can hold a second shard's raw bytes in memory. Disk/RAM stays small and this has no spend or promotion impact, but the claim as written is not what the code guarantees.
  Minimal fix: reword to "≤1 *primary* ref shard resident, plus at most one transient aux shard", and either count aux fetches in `_r6_remote_dl`'s resident counter or assert `evicted_aux_shards >= 1` in the test.

PARITY_AND_BUDGET:

Cross-packer parity: no missing fix or behavioural divergence found between `v5_hf_packer.py` and `converged_v2_packer.py` in any R6 area. `STAGE2_CODEC_MIN_SQNR_DB` is identical (3173-3181 / 2850-2858: 6/8/8/14/14/20/60). `evaluate_stage2_sqnr_gate` is line-equivalent (3184-3401 / 2861-2984), as are the card gate (3419-3429 / 3003-3008), `_codec_group_layout` tuples (3649-3665 / 3185-3201: FP32(1,4), INT64(1,8), MXFP8(32,33), D4H64(64,17), D4H128(128,33), D4STAR(128,25), E8(64,33)), `_compute_sqnr_slice_plan` (3668-3719 / 3204-3255, same `row_align*row_stride<=max_elems` guard and merge rule), `_dequant_slqw_entry*` (3722-3974 / 3258-3468, same alignment asserts at 3766-3768/3841-3844 vs 3294-3295/3358-3360 and same generic `nb==(n_el//grp_w)*grp_b`), `_select_sqnr_candidates` (4585-4635 / 3955-4002), the greedy cover and eviction (4778-4901 / 4137-4330), and both parsers (5466-5502/5409-5432 vs 4716-4752/4660-4683). `row_slices_by_name` appears 24 times in each file, and each branch (MXFP4 4D/3D, NVFP4, MXFP8 MoE/non-MoE, 3D MoE F32/F16/BF16/F8, generic F32/F16/BF16/F8/U8, stdlib MoE/2D) has its slice path in both. Cost functions differ only in idiom (`spec_exact_cost_usd` vs `Fraction(b["hf_job_cost_usd_exact"])`), which the suite pins equal (test 1872-1877) and which `--require-cross-parse` asserts byte-equal (converged 5056-5058).

Budget (exact Fraction arithmetic re-derived from the plan's own items, hf_jobs_staging_plan.json:14-135):
  Full-10 = 827/200 + 99/20 + 33/10 + 22/5 + 33/10 + 77/20 + 11/4 + 22/5 + 143/40 + 99/20 = 7922/200 = 3961/100 = $39.61, exactly at `FULL10_BUDGET_CAP_USD` (3961/100) → `headroom_usd_exact="0"`, `hard_cap_headroom="2039/100"`.
  Core-8F = 827/200 + 990/200 + 880/200 + 660/200 + 770/200 + 880/200 + 990/200 = 5997/200 = $29.985 ≤ 2999/100 → `tier_headroom="1/200"`, `hard_cap_headroom="6003/200"`.
  Core reuse (ex-Goedel) = 5007/200 = $25.035 → cents 2504.
  Hours: `rtx_pro_6000_hours="72/5"` (sum of item hours 15.4 minus 1 cpu-basic hour), `cpu_basic_hours="1"` (Qwen stage-2), `h200_hours="0"`. All five keys (`headroom_usd_exact`, `tier_cap_usd`, `budget_cap_usd`/`hard_cap_usd`, `timeout_inclusive_pricing`, `unpriced_buffer_usd`) plus `items` are present and identical in all four artifacts. No budget drift.

Card spot-checks: v5 `siliqwen4_v2_b2pro.STAGE1` says `PENDING_STAGE2` / `NOT_RUN_IN_STAGE1` (line 54); `siligoedel_v3_v2.STAGE1` and the other 8 say `Stage-2 standalone verify: NOT_RUN`; the Stage-2 card says "Stage-1 packing and Stage-2 standalone verification checked … (4 tensors verified; min SQNR 22.50 dB … floor >= 8.0 dB)" and both `rendered_cards_v5/` and `rendered_cards_conv/` contain the same 11 cards with matching text. Note the plan assigns `stage1_plus_stage2_promote` to Qwen only; the other nine are `stage1_direct_private_target` with honestly-labelled `NOT_RUN` cards — a pre-existing scope decision, not an R6 regression, and not counted above.

session_id: local-a3dcd53bcd02ed38b3f536465662506706ae4e06956f47dbf2fa878097790ab0
```

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1 Western)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360 --cwd ...` (`--enabled-tools read_file --max-turns 48 --time-limit 360`, `route=PASS h4=PASS`, RO snapshot `chmod -R a-w`)
- **Telemetry:** `rc=0`, `elapsed=89.9s`, `8` assistant turns, `28` `effect` events (`1` denied bash, `0` executed bash/write), `log=376,550 B`, `homing=CONVERGING p_fail=0.15 score=+0.69 (0.3ms)`
- **Raw Verdict:** **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 | P1: 0 | P2: 0`)

```text
All evidence gathered. Here is the audit report.

```
VERDICT: CLEAR_FOR_LIVE_SPEND
COUNTS: P0: 0 | P1: 0 | P2: 0

CLOSURE_CHECK:
- P1-1: CLOSED
  - sili_vertical/src/sili_vertical/v5_hf_packer.py:3182-3405 (evaluate_stage2_sqnr_gate) now takes codec_histogram= and fail-closes on empty/malformed histogram, INT64_RAW-only histogram, unknown codecs (STAGE2_SQNR_CODEC_COVERAGE_INCOMPLETE / STAGE2_BAD_SQNR_FLOOR), and on missing_codecs = required - covered after per-tensor floors (all 7 floors present: D4_4D4STAR_H64=6, D4_SHIFT256_H128=8, D4_SHIFT256_H64=8, E8_H64=14, E8_PLE_OFFLINE=14, MXFP8_G32=20, FP32_RAW=60 at L3173-3181).
  - v5_hf_packer.py:3646-3720 (_codec_group_layout, _compute_sqnr_slice_plan): row_align = grp_w/gcd(row_stride,grp_w), budget_rows aligned, merged disjoint first/mid/last ranges, fail-closed on misalignment.
  - v5_hf_packer.py:3723-3810, 3813-3976 (_dequant_slqw_entry_from_fd / _torch_from_fd): exact os.pread row slices with grp_w alignment and OOB checks on both stdlib and torch paths; _iter_safetensors_streaming (L2218+, L2391+, L2614+) supports only_emit_names + row_slices_by_name across MXFP4/NVFP4/MXFP8/F8/F32/I64 paths.
  - v5_hf_packer.py:4585-4640 (_select_sqnr_candidates): >=1 representative per active non-INT64 codec incl. >4M tensors; eff_max = max(max_tensors, len(chosen)) so max_sqnr_tensors cannot truncate a needed codec.
  - v5_hf_packer.py:4740-4870 (_run_zeroshot_dequant_sqnr_verify remote path): greedy minimal multi-shard cover over weight_map, per-shard fetch with finally: eviction (<=1 resident), no-index fallback lists all shards; corrupted >4M MXFP8_G32 in shard-B caught as STAGE2_SQNR_BELOW_THRESHOLD with staging preserved (test_sili_vertical.py:2520-2640).
  - render_hf_model_card (v5_hf_packer.py:3412-3430) propagates codec_histogram and raises CARD_UNVERIFIED_STAGE2_CLAIM; run_live_stage2_verify passes manifest_integrity["codec_histogram"] into both gate and card (v5_hf_packer.py:5213, 5260).
- P2-1: CLOSED — v5_hf_packer.py:5069-5095 and track2b_v2/converged_v2_packer.py:4383-4407 both create out_dir, atomically write status=FAIL stage2_verify_receipt.json (error_code=STAGE2_SQNR_REQUIRED_FOR_PROMOTION, sqnr_gate FAIL, hub_upload.uploaded=False) before raising; asserted in test_sili_vertical.py:2437-2460.
- P2-2: CLOSED — parse_hf_jobs_ps_active_ids (v5_hf_packer.py:5464-5504; converged_v2_packer.py:4708-4754) handles string "status", and rejects r_name=None/empty/non-str when expected_name set (`not isinstance(r_name, str) or not r_name.strip() or r_name.strip() != expected_name`); parse_hf_job_stage handles string status (v5_hf_packer.py:5415-5422); tested at test_sili_vertical.py:3160-3172.
- P2-3: CLOSED — v5_hf_packer.py:5149-5185 and converged_v2_packer.py:4442-4472: unconditional require(s1_rec_path.is_file() and not is_symlink()) -> STAGE2_MISSING_STAGE1_RECEIPT; all 4 anchors checked; SHA256SUMS must contain verification_receipt.json and the .slqw; tested at test_sili_vertical.py:2462-2483.
- P2-4: CLOSED — identical schema (items, tier_headroom_usd_exact, hard_cap_headroom_usd_exact, timeout_inclusive_pricing=true, unpriced_buffer_usd="0") in v5_hf_packer.py:1086-1155, converged_v2_registry.py:908-980, converged_v2_packer.py:251-307, hf_jobs_staging_plan.json:1-150; asserted at test_sili_vertical.py:1859-1875.

FINDINGS: NONE
  (Note, non-blocking: evaluate_stage2_sqnr_gate skips the histogram-coverage check only if both the codec_histogram argument AND sqnr_verify["codec_histogram"] are absent; every in-repo caller — run_live_stage2_verify and render_hf_model_card in both packers, plus the verify payload itself — always supplies it, so the live path cannot bypass coverage.)

PARITY_AND_BUDGET:
- v5_hf_packer.py vs converged_v2_packer.py: equivalent R6 logic in all audited sections (gate, slice plan, fd dequant, candidate selection, multi-shard evicting fetch, skip-sqnr FAIL receipt, unconditional Stage-1 receipt, parse hardening). Differences are naming/schema-label only (e.g. "sili_vertical.stage2_verify_receipt.v4" vs "track2b.stage2_verify_receipt.v4", _safe_read_regular_bytes vs _safe_open_read_bytes); no missing fix found.
- Exact Fractions verified identical across all four sources: Full-10 total_usd_exact="3961/100", headroom "0", hard_cap_headroom "2039/100"; Core-8F "5997/200" with tier headroom "1/200", hard-cap headroom "6003/200"; reuse "5007/200"; h200_hours "0"; cpu_basic_hours "1"; budget_cap_usd/hard_cap_usd "60" (hf_jobs_staging_plan.json:1-150, items list sums to 3961/100).
- Rendered cards: rendered_cards_v5/ and rendered_cards_conv/ each contain 9 STAGE1 NOT_RUN + 1 PENDING_STAGE2 + 1 Stage-2 verified card; STAGE2 card truthfully reports verified scope with NOT_RUN_IN_STAGE2 for NLL/PPL and LoRA.
- Zero live jobs / zero cloud spend confirmed by receipt (dry-run matrices only, 38/38 RC=0).
```
```

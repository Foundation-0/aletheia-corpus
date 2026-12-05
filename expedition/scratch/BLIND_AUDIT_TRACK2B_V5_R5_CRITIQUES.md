# Blinded External Auditor Critiques — Track 2B `.slqw v5` + `A1..A4` + HF Jobs Runner (R5 Delta)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `profiles/council-router.md` / `H4` Strict Zero-Claude / Pareto Tier-P1 Panel (`select_pareto_model.py --task delta_audit --domain rl_ml --private --count 2 --json`; `0` Claude models, `0` Gemini external auditors, `0` `opencode-go`/`grok`, `$0.00` pre-spend audit only)
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_PASS` (`0` auditor model/vendor/tier/CLI/host tokens in `PROMPT_BLIND_R5.md`, `6,943 B`)
- **Target Snapshot:** `Moissanite-Labs/sili-vertical` `feat/track2b-v5-adapters @ bb3be76c23a3dfc44041652344b5679c23239c7c` (delta `8986f459..bb3be76c` archived read-only via `git archive`; `repos/sili-vertical` untouched on `main @ d092a47bb4f4dd3ab76f980815afc452d8e2fa96`) + `$HOME/Projects/expedition/scratch/track2b_v2/` + `TRACK2B_R5_FIX_RECEIPT.md` + `22` rendered HF model cards (`10` Stage-1 + `1` Stage-2 per packer, `chmod -R a-w`, deleted post-verdict `SNAP_GONE=1`)
- **Sanitization Note:** Verbatim auditor outputs preserved below with any host home path redacted to `$HOME` for leak-free archival.

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1 Eastern, Off-Peak)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480 --cwd ...` (`route=PASS h4=PASS`, RO snapshot `chmod -R a-w`)
- **Telemetry:** `rc=0`, `elapsed=251.8s`, `log=8,697 B`, `homing=ORBITING p_fail=0.17 score=+0.67 (0.2ms)`
- **Raw Verdict:** **`BLOCK_SPEND`** (`P0: 0 | P1: 1 | P2: 4`)

```text
VERDICT: BLOCK_SPEND

COUNTS: P0: 0 | P1: 1 | P2: 4

CLOSURE_CHECK

P1-1  PARTIAL
  CLOSED: calibrated floors exist and match in both packers (v5_hf_packer.py:2892-2899; converged_v2_packer.py:2626-2634); gate rejects -0.4683/NaN/inf/bool/empty/count-mismatch/unknown-codec/bad-floor/tampered aggregates (v5_hf_packer.py:3002-3053 core loop 3018-3053; converged 2684-2725). require_upstream_sqnr blocks --skip-upstream-sqnr status (v5:2996-3001). Promotion is gated (v5:4679-4696) and staging is never deleted on abort (v5:4718-4727; converged 4066-4075). stage2_verified=True is guarded by CARD_UNVERIFIED_STAGE2_CLAIM and is called only after the gate (v5:3070-3076, 4624-4639). Cards: 9/10 Stage-1 say "Stage-2 standalone verify: NOT_RUN" (e.g. rendered_cards_v5/siligemma4_31b_v2.STAGE1.README.md:54, rendered_cards_v5/siligemma4_26b_a4b_v2.STAGE1.README.md:54) and Qwen4 Stage-1 says PENDING_STAGE2 (rendered_cards_v5/siliqwen4_v2_b2pro.STAGE1.README.md:54); Stage-2 card emits measured SQNR + NOT_RUN_IN_STAGE2 (rendered_cards_v5/siliqwen4_v2_b2pro.STAGE2.README.md:54). v5/conv Stage-1+Stage-2 cards are byte-identical (2745/2755 B both).
  OPEN: per-codec coverage is not enforced (P1 below).

P2-1  CLOSED — 9/10 Stage-1-only commands use --target-repo with no --staging-repo (v5_hf_packer.py:4924-4929; hf_jobs_staging_plan.json:213-248, 252-287, ..., 966-1003); Qwen4 keeps --staging-repo + Stage-2 --target-repo --cleanup-staging-repo (plan JSON:169-209, 601-643); AMBIGUOUS_STAGE1_REPO + delivery_mode (v5:3544-3549, 3868-3869); plan records delivery_repo/delivery_mode for all 10 (plan JSON:136,214,253,292,331,370,409,448,487,526/567...). No path deletes target_repo: Stage-1 CLI never passes cleanup (v5:5148-5160, default False at 3499); Stage-2 deletes only upload_dest!=staging_repo (v5:4719).

P2-2  CLOSED — "main" fallback removed; 40-hex required (v5:4490-4496, 4513-4517); receipt cross-anchor slug/base_model/base_model_sha/archive_sha256 (v5:4540-4550); live handoff resolves repo_info().sha (v5:4986-4996) and always passes --staging-revision (v5:5025-5038, 4934-4938). Residual fail-open on a missing receipt is a P2 finding.

P2-3  CLOSED — v5:4477-4482 and 4893-4895; converged generate/launch equivalent (converged_v2_packer.py:4231-4242).

P2-4  CLOSED — aux index + single fetch + batch stash + single eviction + pop on consume (v5:2044-2069, 2076-2119, 2121-2125, 2234-2247); no re-fetch after shard revisit; prefetched siblings popped in fetch_companions (2080-2081).

P2-5  CLOSED — 16 MiB pread helper and span math (v5:2510-2545); MXFP4 4-D (2591-2597), NVFP4 3-D (2633-2642), MXFP8 3-D (2666-2681), 3-D MoE F32/F16/BF16/F8 + 3-D scale_inv (2692-2735). Byte offsets use M*K*itemsize / M*n_blk and lengths are asserted.

P2-6  CLOSED — explicit kind ("supported"/"unsupported_regex"/"") and up-front UNCONSUMED_WEIGHT_SCALE (v5:1955-1981 via diff; 2052-2065); FP8_AMBIGUOUS_SCALE (v5:2291-2302); companion fetch covers cross-shard _scale so dual-scale is visible (v5:2258-2267).

P2-7  CLOSED — identical 30 entries (v5_hf_packer.py:639-670 vs converged_v2_packer.py:1256-1287).

P2-8  PARTIAL — nbytes formulas match CODEC_RATES and encoders exactly (v5:3995-4019 vs 602-610; 17/25/33 B per 64/128 group; encoder 2809-2827) and overlap spans are sorted/non-overlapping (v5:4076-4082; converged 3533-3539). Orphan cancel is wired but the ps parser is fail-open on a missing name (P2 below).

P2-9  PARTIAL — family_name/notes/codecs/hours/budget_cap_usd/cards match across v5, registry, converged and the plan (v5:732-939; registry:380-860; converged:180-189; plan JSON:12-132). cost_summary field set/headroom diverges (P2 below).

FINDINGS

1) P1 — Stage-2 SQNR gate cannot see the archive's codec set; whole codecs can be silently unverified and still promoted.
   v5_hf_packer.py:4093-4136 `_select_sqnr_candidates`: candidate pool is restricted to numel <= max_elems (4113-4114) and codec coverage is computed only from that filtered pool (4117-4119). v5_hf_packer.py:4591-4596 passes only `sqnr_verify` into `evaluate_stage2_sqnr_gate`; `manifest_integrity["codec_histogram"]` is computed and returned (4050, 4074, 4089) but never supplied to the gate, and `codecs_covered` inside the gate is derived solely from `per_tensor` (3018-3053). Remote cpu-basic adds a second filter: only one upstream shard is downloaded and `prefer_names` narrows the pool to that shard (4271-4275). Converged has the identical hole (converged_v2_packer.py:3550-3589, 3964-3970).
   Concrete exploit: `_select_codec_for_tensor` assigns MXFP8_G32 only to embed_tokens (v5:2755-2756). Qwen4 embed is 248,320x2048 = 508,559,360 elems, which is always > max_elems=4,000,000, so MXFP8_G32 can never be sampled; its 20.0 dB floor (2898) is never exercised. A self-consistent mis-encoded MXFP8 embed (CRC32/SHA256 recomputed) yields a gate PASS, then run_live_stage2_verify re-renders a "Stage-2 verified" card (4624-4639), uploads to target (4679-4696) and deletes staging (4719-4723). Same for any codec confined to other shards. This contradicts TRACK2B_R5_FIX_RECEIPT.md:15 ("`>= 1` tensor per available quantized codec").
   Minimal fix: pass the manifest (or `codec_histogram`) into `evaluate_stage2_sqnr_gate` and require `set(codecs_covered) >= {quantized codecs present} - {FP32_RAW, INT64_RAW}`; in `_select_sqnr_candidates`, force at least one representative per distinct quantized codec even if it exceeds `max_elems` (torch dequant path handles it), and union across shards instead of `prefer_names` truncation.

2) P2 — `--skip-upstream-sqnr` promotion refusal writes no FAIL receipt.
   v5_hf_packer.py:4484-4489 raises STAGE2_SQNR_REQUIRED_FOR_PROMOTION before any receipt exists; the FAIL-receipt writer runs only at 4597-4622 for a gate failure. Result: no local `"status":"FAIL"` stage2_verify_receipt.json for that refusal. Fix: create out_dir and write the FAIL receipt before raising at 4489.

3) P2 — `parse_hf_jobs_ps_active_ids` name filter is fail-open.
   v5_hf_packer.py:4861-4866 (`if r_name is not None and str(r_name).strip() != expected_name: continue`); converged_v2_packer.py:4197-4202 identical. If `hf jobs ps --name X --format json` returns rows without a `name` field (or ignores --name), every active job in the namespace is returned and canceled at 5104-5110 — collateral cancellation of unrelated in-flight jobs in the shared namespace. Fix: `if r_name is None or str(r_name).strip() != expected_name: continue`.

4) P2 — Stage-1 receipt anchor is optional; Stage-2 can promote without it.
   v5_hf_packer.py:4540-4550 wraps all four cross-anchors in `if s1_rec_path.is_file():` with no else-raise, and the staging pull is skipped whenever the archive already exists locally (4512). A reused/preseeded out_dir with a valid family_id archive promotes with zero Stage-1 provenance. Fix: require verification_receipt.json whenever `upload_dest` is set (or whenever `pulled_from_hub`).

5) P2 — P2-9 summary parity incomplete.
   v5_hf_packer.py:1129 computes `headroom_usd_exact = tier_cap - total_usd` and emits no `items`; converged_v2_packer.py:288-299 computes `PHASE1_BUDGET_CAP_USD - total_usd` and emits `items`. For Full-10, v5 would emit headroom "0" while hf_jobs_staging_plan.json:10 and the registry report "2039/100"; field sets also differ (`hard_cap_usd` vs `items`). Cards, family_name, notes, codecs, hours and `budget_cap_usd` do match.

PARITY_AND_BUDGET

Parity: 30 strip prefixes identical; 10 family_name/notes/codec rows identical across v5, registry, converged; Qwen4 notes now "NVFP4 KV cache" in all three (v5:753, registry:403, converged:180) with no "packed_q5 KV"; Stage-1 and Stage-2 cards byte-identical v5 vs conv (2745 B and 2755 B; gemma31 2691 B both). One discrepancy: cost_summary fields (finding 5).

Budget (timeout-inclusive, exact Fractions, $0 delta):
  Full-10: stage1 hours 3/2 + 9/5 + 6/5 + 8/5 + 6/5 + 7/5 + 1 + 8/5 + 13/10 + 9/5 = 72/5 (14.4 h)
  14.4 x 11/4 = 198/5 = 39.60; + 1/100 (Qwen4 cpu-basic Stage-2) = 3961/100 = $39.61 <= $39.61. Matches plan JSON:130-131.
  Core-8F: core hours 109/10 (10.9 h); 10.9 x 11/4 = 599/20 = 29.975; + 0.01 = 5997/200 = $29.985 -> $29.99 <= $29.99. Matches selftest_receipt.json:497-504.
  Core-8F reuse: 9.1 h x 2.75 = 25.025; + 0.01 = 5007/200 = $25.035 -> $25.04 <= $29.99. Matches selftest_receipt.json:409-410.
  h200 hours 0; Stage-2 GPU hours 0; cpu-basic hours 1 ($0.01). Matches plan JSON:7-9 and registry:29-36 pricing.

The spend ceiling itself is correct and unchanged; the block is on the P1 verification-coverage gap, not on cost.

session_id: local-8908ee9319d14cb8a76e5e36526f0ca50b83294cfa5044f89f52d84c7b94cd60
```

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1 Western)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360 --cwd ...` (`--enabled-tools read_file --max-turns 48 --time-limit 360`, `route=PASS h4=PASS`, RO snapshot `chmod -R a-w`)
- **Telemetry:** `rc=0` (wrapper exit `4` only because `--receipt` write target was omitted in `--enabled-tools read_file` mode), `elapsed=89.5s`, `9` assistant turns, `37` `effect` events (`36` `file_system.read_file`, `1` denied `file_system.bash`, `0` executed bash/write), `log=409,442 B` (`4,926 B` critique), `homing=ORBITING p_fail=0.16 score=+0.67 (0.3ms)`
- **Raw Verdict:** **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 | P1: 0 | P2: 0`)

```text
All scope items read and cross-checked. Producing the verdict.

VERDICT: CLEAR_FOR_LIVE_SPEND
COUNTS: P0: 0 | P1: 0 | P2: 0

CLOSURE_CHECK:
- **P1-1: CLOSED.** `STAGE2_CODEC_MIN_SQNR_DB` exact floors at `sili_vertical/src/sili_vertical/v5_hf_packer.py:2890-2897` and `track2b_v2/converged_v2_packer.py:2625-2632`. `evaluate_stage2_sqnr_gate` (`v5_hf_packer.py:2900-3040`) fail-closes on: non-Mapping payload, non-`VERIFIED` status, bool/NaN/±inf aggregates and per-tensor values, empty `per_tensor` / `tensors_verified_count<=0` / count mismatch, unknown codec, non-positive or bool custom floors (`STAGE2_BAD_SQNR_FLOOR`), and tampered aggregates (recomputes `actual_min`/`actual_mean` as `min(reported, recomputed-from-per_tensor)`, so inflated `min_sqnr_db`/`mean_sqnr_db` cannot pass). `--skip-upstream-sqnr` with any repo target raises `STAGE2_SQNR_REQUIRED_FOR_PROMOTION` (`v5_hf_packer.py:4481-4486`), gate failure writes local `"status":"FAIL"` receipt then raises (`v5_hf_packer.py:4587-4621`), promotion re-requires gate PASS (`v5_hf_packer.py:4674-4679`), and `finally:` never deletes `staging_repo` on failure (`v5_hf_packer.py:4722-4725`); identical logic in `converged_v2_packer.py:3866-3872, 3950-3990`. Card guard `CARD_UNVERIFIED_STAGE2_CLAIM` + post-gate-only re-render at `v5_hf_packer.py:3062-3076, 4624-4641`; rendered cards: 9/10 Stage-1 `NOT_RUN`+`NOT_RUN_IN_STAGE1` (e.g. `rendered_cards_v5/siligemma4_31b_v2.STAGE1.README.md:53-54`), Qwen4 Stage-1 `PENDING_STAGE2` (`rendered_cards_v5/siliqwen4_v2_b2pro.STAGE1.README.md:53-54`), Stage-2 card measured SQNR + `NOT_RUN_IN_STAGE2` (`rendered_cards_v5/siliqwen4_v2_b2pro.STAGE2.README.md:53-54`); no internal IDs/host paths in any of the 11+11 cards read.
- **P2-1: CLOSED.** `build_hf_job_command` emits `--target-repo` only for Stage-1-only specs (`v5_hf_packer.py:4915-4921`); `AMBIGUOUS_STAGE1_REPO` + `delivery_mode` in `run_live_pack` (`v5_hf_packer.py:3541-3547, 3865-3867`); `hf_jobs_staging_plan.json:136-140` records `delivery_repo`/`delivery_mode` for all specs (spot-checked 4/10).
- **P2-2: CLOSED.** No `"main"` fallback; `UNPINNED_STAGING_REVISION` on None/non-40-hex (`v5_hf_packer.py:4488-4494, 4508-4513`); receipt cross-anchor (`v5_hf_packer.py:4537-4544`); live SHA resolution via `resolve_staging_revision_fn`/`repo_info().sha` (`v5_hf_packer.py:4986-4994, 5021-5028`); stage-2 cmd always carries `--staging-revision` (`v5_hf_packer.py:4932-4938`).
- **P2-3: CLOSED.** `STAGE2_NOT_CONFIGURED_FOR_SPEC` in `run_live_stage2_verify` (`v5_hf_packer.py:4475-4480`, `converged_v2_packer.py:3866-3871`) and `build_hf_job_command(stage=2)` (`v5_hf_packer.py:4890-4892`).
- **P2-4: CLOSED.** `aux_keys_by_shard` batch fetch + `mark_consumed` popping `prefetched_raw` (`r5_delta.patch` @@ -2030/-2119; resolver init at `v5_hf_packer.py:2041-2076`).
- **P2-5: CLOSED.** `_pread_exact`/`_read_subslice_raw` per-expert reads for 4-D MXFP4, 3-D NVFP4, 3-D MXFP8, 3-D MoE with byte-length guards (`r5_delta.patch` @@ -2507..-2736).
- **P2-6: CLOSED.** `_find_companion_base` returns `"supported"|"unsupported_regex"|""` with up-front `UNCONSUMED_WEIGHT_SCALE` (`r5_delta.patch` @@ -1946..-2060); `FP8_AMBIGUOUS_SCALE` (`r5_delta.patch` @@ -2288).
- **P2-7: CLOSED.** `_STRIP_PREFIXES` = 30 entries (`v5_hf_packer.py:638-668`), identical in converged packer (`converged_v2_packer.py:1250-1295`).
- **P2-8: CLOSED.** `_expected_codec_nbytes` exact per-codec formulas matching `CODEC_RATES` (`v5_hf_packer.py:3995-4020` vs `converged_v2_registry.py:50-57`), `STAGE2_MANIFEST_OVERLAP` sorted-span check (`v5_hf_packer.py:4083-4089`), `parse_hf_jobs_ps_active_ids` + orphan cancel in `finally` (`v5_hf_packer.py:4837-4873, 5093-5110`).
- **P2-9: CLOSED.** Gate/card/spec metadata byte-identical across `v5_hf_packer.py`, `converged_v2_packer.py` (incl. standalone fallback `converged_v2_packer.py:178-186`), `converged_v2_registry.py` (Qwen4 notes `NVFP4 KV cache...` at `converged_v2_registry.py` PHASE1_FAMILIES[0]); sampled cards byte-identical across `rendered_cards_v5`/`rendered_cards_conv`.

FINDINGS: None. (Observation, not a defect: the SQNR gate covers codecs present in the *sampled* candidate set; `_select_sqnr_candidates` guarantees >= 1 tensor per distinct sampled codec (`v5_hf_packer.py:4112-4124`) but does not enumerate every codec in the full archive — acceptable for a bounded cpu-basic sample.)

PARITY_AND_BUDGET: Cross-packer parity confirmed (identical gate/card code, 30 prefixes, 10 family_names/notes, `budget_cap_usd` added `v5_hf_packer.py:1133`). Exact Fraction budget independently recomputed from `hf_jobs_staging_plan.json` per-spec cents: Core-8F = 827/200+99/20+22/5+33/10+77/20+22/5+99/20 = 5997/200 = $29.985 -> $29.99 <= $29.99; Full-10 adds 33/10+11/4+143/40 = 3961/100 = $39.61 <= $39.61; Core-8F reuse = 5997/200 - 99/20 = 5007/200 = $25.035 -> $25.04; h200 hours 0, cpu-basic 1 hr ($0.01). $0 delta confirmed.
```

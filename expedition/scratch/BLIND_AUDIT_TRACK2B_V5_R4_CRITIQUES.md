# Blinded External Auditor Critiques — Track 2B `.slqw v5` + `A1..A4` + HF Jobs Runner (R4 Delta)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `profiles/council-router.md` / `H4` Strict Zero-Claude / Pareto Tier-P1 Panel (`select_pareto_model.py --task delta_audit --domain rl_ml --private --count 2 --json`; `0` Claude models, `0` Gemini external auditors, `0` `opencode-go`/`grok`, `$0.00` pre-spend audit only)
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_PASS` (`0` auditor model/vendor/tier/CLI/host tokens in `PROMPT_BLIND_R4.md`, `9,886 B`)
- **Target Snapshot:** `Moissanite-Labs/sili-vertical` `feat/track2b-v5-adapters @ 8986f459a727245b8feb32db29441277cb008cb7` (delta vs `b2fbfe398534555c36fdc271ea66c707aaddba2d`; archived read-only via `git archive`; `repos/sili-vertical` untouched on `main @ d092a47bb4f4dd3ab76f980815afc452d8e2fa96`) + `$HOME/Projects/expedition/scratch/track2b_v2/` + `TRACK2B_R4_FIX_RECEIPT.md` + `20` rendered HF model cards (`chmod -R a-w`, deleted post-verdict `SNAP_GONE=1`)
- **Sanitization Note:** Verbatim auditor outputs preserved below with local host home references redacted to `$HOME` for leak-free archival.

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1 Eastern, Off-Peak)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480 --cwd ...` (`route=PASS h4=PASS`, RO snapshot `chmod -R a-w`)
- **Telemetry:** `rc=0`, `elapsed=332.7s`, `log=13,107 B`, `homing=ORBITING p_fail=0.20 score=+0.60 (0.2ms)`
- **Raw Verdict:** **`BLOCK_SPEND`** (`P0: 0 | P1: 1 | P2: 10` header / `11` itemized P2s)

VERDICT: BLOCK_SPEND

COUNTS: P0: 0 | P1: 1 | P2: 10

---

CLOSURE_CHECK

P1-1 (surrogate NLL/PPL) — CLOSED for the surrogate, OPEN for the verification claim.
- Surrogate fully deleted: no `_STAGE2_HELDOUT_CORPUS_SPLITS`, `_causal_lm_logits`, `_run_lora_recovery_and_nll_eval` or `--live-eval-lora` remains in either packer (r4_delta.patch:1001-1058, 1299-1304, 1628-1721, 1978; parser flag replaced at v5_hf_packer.py:4548-4549; tests import/use replaced at r4_delta.patch:2305-2318). Both packers now only expose `run_live_stage2_verify` (v5_hf_packer.py:4039; converged_v2_packer.py:3501).
- Stage-2 is `cpu-basic`, 60m: v5_hf_packer.py:743, 4401-4402; converged_v2_registry.py:399-401; converged_v2_packer.py:180, 1212-1213; hf_jobs_staging_plan.json:170-206. `--device cpu` is emitted for cpu flavors (v5_hf_packer.py:4416-4418), and the CUDA guard is bypassed for `device="cpu"` (1553-1569), so no GPU-only path is required.
- Honest labels exist: `real_causal_lm_nll_ppl_status = NOT_RUN_IN_STAGE2`, `lora_k1_recovery_status = NOT_RUN_IN_STAGE2` (v5_hf_packer.py:4183-4184; converged_v2_packer.py:3603-3604), no `lora_k1_recovery.safetensors` is written (v5_hf_packer.py:4200-4211), and the string is present in all rendered cards (e.g. rendered_cards/siliqwen4_v2_b2pro.README.md:54; rendered_cards_conv/siliqwen4_v2_b2pro.README.md:53).
- cpu-basic feasibility is OK: verification is streaming (v5_hf_packer.py:1338-1347), dequant is bounded to ≤4M elements (2979-2995, 3723-3746), and the remote ref pulls at most one upstream shard with immediate eviction (3873-3943). PEP 723 declares `torch`, `safetensors`, `huggingface_hub` (v5_hf_packer.py:4-9), so the stage-2 script has its imports.
- OPEN part: see P1-R4-1 — the card text claims SQNR for Stage-1 and for all ten models, and the new SQNR check has no acceptance threshold.

P1-2 (cross-shard companion scales) — CLOSED (both packers, both directions, fail-closed).
- `resolve_local_shards_with_index` returns the full `weight_map` (v5_hf_packer.py:1444-1474; converged_v2_packer.py:1779-1802).
- `CrossShardScaleResolver` pre-plans every known-suffix companion whose base weight is in a different shard, materialises companions BEFORE any tensor is emitted and only then evicts (v5_hf_packer.py:2039-2079; converged 1925-1963), so an aux shard cannot be evicted before its bytes are in memory. Reverse order is handled by prefetch into `prefetched_raw` and skipping the key from payload emission (v5 2193-2201, 2321-2323; converged 2010-2016, 2168-2170). Forward order re-fetches the aux shard and evicts it, then the main loop re-downloads that shard in its own turn (v5 3304-3314, 3360-3416) — wasteful but correct.
- Missing/unconsumed/unscaled are all fail-closed: `ST_SCALE_COMPANION_CROSS_SHARD` (2063-2068), `UNCONSUMED_WEIGHT_SCALE` repo-wide (2070-2078, 425-426), `UNSCALED_U8_WEIGHT` on 2D+ U8 in both torch and stdlib branches (2439-2444, 2602-2607; converged 2255-2260). `_RX_WEIGHT_SCALE_COMPANION` now covers `_proj` and `scales` (1920-1922), and `_find_companion_base` handles `_proj_scale` via the exact-suffix branch (1942-1956).
- Parity: the resolver, candidate discovery, marking and eviction logic are line-for-line equivalent in both packers (v5 2019-2278 vs converged 1905-2085). No early-eviction, disk-blowup or deadlock defect found.

P2-1..6 — all CLOSED as stated:
- P2-1 `expand_plan_command_argv` (v5_hf_packer.py:4347-4366, wired 4463; converged 3743-3761, 3834) + `command_argv_mode`/note in the plan (4653-4662; hf_jobs_staging_plan.json:2).
- P2-2 `cleanup_staging_repo_on_error=False` default + `upload_started` gate (v5_hf_packer.py:3184, 3569, 3625-3641; converged 2803, 3084, 3133-3148).
- P2-3 hybrid MoE order `spec.moe_intermediate_size > 0` first (v5_hf_packer.py:1416-1424; converged 664-670 — verified identical).
- P2-4 exactly 22 identical prefixes (v5_hf_packer.py:639-662; converged 1256-1279).
- P2-5 `_can_use_torch_safetensors` checks both packages (v5_hf_packer.py:1925-1934, used 2280 and 3797; converged 1824-1832, 2087, 3288).
- P2-6 `LORA_UNSUPPORTED_TARGET` in the runtime (slqw4_native_runtime.py:795-807), matching `validate_lora_sidecar_contract` in both packers (v5_hf_packer.py:2861-2890; converged 2573-2597).

---

FINDINGS

P1-R4-1 (blocking) — verification claims and the promotion gate are not truthful for 9/10 archives, and the new SQNR check cannot fail on SQNR.
- Every rendered card states: "Stage-1 and Stage-2 verify ... header routing metadata, payload CRC-32, SHA256SUMS file parity, and zero-shot dequantization SQNR against pinned upstream weights" (rendered_cards/siliqwen4_v2_b2pro.README.md:54, siligemma4_26b_a4b_v2:54, silinemotron35_30b_v2:55, siligoedel_v3_v2:54, siliinkling2_mini_v2:54, and identical text in rendered_cards_conv/*). The same sentence is emitted by both renderers (v5_hf_packer.py:2850-2852; converged_v2_packer.py:2563-2566).
- That is false for Stage-1: `run_live_pack` never computes SQNR; it only does header/CRC/SHA (v5_hf_packer.py:3468-3474) and SHA256SUMS (3557-3562).
- It is false for 9 of 10 cards: only `siliqwen4_v2_b2pro` defines `hf_job_stage2_flavor` (v5_hf_packer.py:743; all others 763-765, 783-784, 804-805, 825-826, 846-847, 866-867, 886-887, 906-907, 927-928), the launcher only adds stage 2 when it is set (4483), and the plan contains `stage2_cmd` only for qwen (hf_jobs_staging_plan.json:170-206; nothing at 208-243 ff.).
- Stage-1 uploads that card into the staging repo on every paid job: README is written at 3520 and the whole out-dir is uploaded at 3565-3585.
- No SQNR acceptance criterion exists: `sqnr_db` is only checked for finiteness (v5_hf_packer.py:3979-3981), returned (4025-4036), and never inspected by the caller (4153-4168). Converged is identical (3452-3453, 3487-3498). A cross-shard or codec dequant that is wrong on unsampled tensors promotes anyway.
- Coverage is ~4 tensors ≤4M elements (3723-3746) out of ~30k tensors — 0.01%, and codec coverage is only "first of each codec seen".
Impact: the $25–40 run publishes nine cards asserting a Stage-2 SQNR verification that never happens, and the one verified card can promote an archive whose dequant is arbitrarily bad. This is the same failure class R3-P1-1 blocked on.
Minimal fix: render the Scope block from the actual receipt (per-stage, per-model, with `SQNR = NOT_RUN` when no stage-2 ran); add `require(min_sqnr_db >= floor)` plus ≥1 tensor per codec before `upload_dest` promotion; treat `--skip-upstream-sqnr` as promotion-blocking.

P2-1 — Placeholder integrity fields in the review cards: `archive_bytes = 7,000,000,000` and SHA-256 = 64 zeros in all 20 rendered cards (rendered_cards/*:24-25; rendered_cards_conv/*:24-25). If these renders are ever uploaded they are false integrity claims; the renderer accepts both as arguments (v5_hf_packer.py:2779-2782), so only the fixture set is affected.

P2-2 — Only 1 of 10 archives is ever promoted; nine staging repos are written and never cleaned (`--target-repo`/`--cleanup-staging-repo` only in qwen's stage-2 command, hf_jobs_staging_plan.json:203-205; `build_hf_job_command` stage-2 at v5_hf_packer.py:4416-4421). Budget is unaffected; the "Full-10" deliverable is 1 published model.

P2-3 — Stage-2 pull is unpinned: `snapshot_download(..., revision=staging_revision or "main")` (v5_hf_packer.py:4117-4124; converged 3548-3551) while the plan passes no `--staging-revision` (hf_jobs_staging_plan.json:198-205). Verification and promotion are therefore of whatever `main` HEAD is at pull time, with no external anchor to the Stage-1 commit.

P2-4 — `run_live_stage2_verify` accepts slugs with no Stage-2 spec and still reports `stage2_hardware_flavor="cpu-basic"`, using the Stage-1 timeout as the cap (v5_hf_packer.py:4103, 4110-4111; converged 3535, 3542-3543). Not reachable from the plan, but reachable by CLI and would mint a misleading receipt.

P2-5 — HF trust-root breadth: `_hf_cache_roots` trusts `HF_HOME` itself and `$HOME/.cache/huggingface` in addition to `.../hub` (v5_hf_packer.py:1151-1157; containment at 1196-1202). Any regular file under those trees satisfies `SAFE_OPEN_SYMLINK` containment.

P2-6 — Auxiliary shard churn: `fetch_companions` downloads the same aux shard once per primary shard that references it (v5_hf_packer.py:2063-2079), and `prefetched_raw` entries are only popped when consumed, so companions consumed by an earlier shard stay resident (2034, 2056-2058). Bandwidth/IO amplification; memory growth is scale-sized only.

P2-7 — Stdlib fallback is not memory-bounded for real MoE: the stdlib reader `pread`s an entire 3-D tensor and `struct.unpack`s it into a Python list before slicing experts (v5_hf_packer.py:2609-2623). A 256-expert BF16 slice is multiple GB of Python floats on cpu-basic; the "clean fallback" of P2-5 is proven only on toy fixtures (r4_delta.patch:2579-2598). Production is protected only because PEP 723 installs torch/safetensors.

P2-8 — Companion classifier false positives: `_find_companion_base` returns `is_known=False` for regex-only suffixes (`_scale_<n>`, or `*_proj_scales` without a `_blocks` twin), so those are neither cross-shard-planned nor prefetched (v5_hf_packer.py:1937-1956, 2043-2047) and then hard-fail as `UNCONSUMED_WEIGHT_SCALE` (2270-2278); an F8 weight carrying both `_scale_inv` and `_scale` also fails because the marking chain is `elif` (2245-2248). Fail-closed, but it can reject legitimate layouts.

P2-9 — Strip prefixes still asymmetric: only `model.language_model.vision_tower.` was added (v5_hf_packer.py:658; converged 1275); `model.language_model.vision_model./visual./multi_modal_projector./audio_tower./embed_vision.` are absent from both. On such a layout, ViT tensors get packed (bloat) or trip `UNSCALED_U8_WEIGHT`. Not verifiable offline against the pinned configs.

P2-10 — Manifest audit checks bounds/alignment only, not per-codec `nbytes`↔`shape` (v5_hf_packer.py:3681-3712; converged 3180-3210); a truncated-but-in-bounds entry passes unless it is one of the 4 sampled tensors. Related: a CLI submit timeout leaves an untracked job (`hf jobs uv run` may have created it) that is never in `active_job_ids` and so is never cancelled (v5_hf_packer.py:4467-4472, 4488-4490); bounded by the job's own `--timeout`.

P2-11 — Card parity divergence between packers: converged omits `spec.notes` and the Layers/Hidden/Vocab row (converged_v2_packer.py:2541-2570 vs v5_hf_packer.py:2811-2857), and the title strings differ because the registries differ (rendered_cards_conv/siligemma4_26b_a4b_v2.README.md:15 "Gemma-4 26B-A4B (MoE Sibling)" vs rendered_cards/siligemma4_26b_a4b_v2.README.md:15 "SiliGemma-4 26B-A4B v2"). Same slug, two different public cards.

No P0 found: no double-launch (per-spec stage ordering 4481-4522 / converged 3852-3889), budget guard on cumulative elapsed spend (4500-4506 / 3872-3876), cancel teardown on failure (4533-4540 / 3896-3903), and staging preserved on abort (4250-4258 / 3657-3665).

---

BUDGET_AND_PARITY

Exact arithmetic (verified from spec fields, not the receipt):
- Core stage-1 hours: 1.5 + 1.8 + 1.6 + 1.2 + 1.4 + 1.6 + 1.8 = 10.9 h (v5_hf_packer.py:741, 763, 804, 825, 846, 886, 927) → 10.9 × 11/4 = 29.975.
- Core stage-2: only qwen, 60 min × 1/100 = 0.01 → 29.985 = 5997/200 ≤ 2999/100 ($29.99); `total_cents` = int(29.985·100+0.5) = 2999 ✓.
- Full-10: 10.9 + 1.2 + 1.0 + 1.3 = 14.4 h → 39.6 + 0.01 = 39.61 = 3961/100 ≤ 3961/100; cents 3961 ✓ (matches hf_jobs_staging_plan.json:126-131).
- Reuse net: (10.9 − 1.8) × 11/4 + 0.01 = 25.025 + 0.01 = 25.035 = 5007/200; cents 2504 ✓ (compute_cost_summary v5_hf_packer.py:1102-1120; converged 282-296).
- Caps enforced at v5_hf_packer.py:1099-1101 and 4451-4461; tier caps 1212-1213 (converged) and 597-598 (v5). Plan's `budget_cap_usd:"60"` (hf_jobs_staging_plan.json:4) is the hard cap while `tier_cap_usd:"3961/100"` is what the launcher enforces — no gap.
- No h200 hours anywhere (plan 9; specs 743/763…), so the R3 $5.99 Stage-2 line is genuinely removed.

Parity: resolver/streaming/stage-2/cost/prefixes/LoRA contract are equivalent (citations in CLOSURE_CHECK); the divergences are card body/title (P2-11), `budget_cap_usd` present only in the converged summary (converged 298 vs v5 1121-1125), and the embedded fallback registry using unrounded hours (converged 260-261) — numerically identical here because every spec is an exact 6-minute multiple. `CORE8F_BUDGET_CAP_USD`/`FULL10_BUDGET_CAP_USD` are defined locally in the standalone packer (converged 1212-1213), so the launcher does not NameError.

Card cleanliness: no internal IDs, host paths, secrets or marketing slop — scanner regexes (v5_hf_packer.py:619-637) and scan (2749-2772) would reject them, and the inspected cards contain only repo_id, 40-char SHAs, namespace and the license notice (rendered_cards/* and rendered_cards_conv/*). The defects are the placeholder SHA/size (P2-1) and the verification-scope sentence (P1-R4-1), not leakage.

session_id: local-1d8e04a3da3d2691d9b437cd3c8452f1b38635194994bc3b9e088f0f20cb6701

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1 Western)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360 --cwd ...` (`--enabled-tools read_file --max-turns 48 --time-limit 360`, `route=PASS h4=PASS`, RO snapshot `chmod -R a-w`)
- **Telemetry:** `rc=0`, `elapsed=221.0s`, `8` assistant turns, `32` `effect` (`read_file`-only, `0` bash/write) events, `log=560,188 B`, `homing=ORBITING p_fail=0.18 score=+0.64 (0.3ms)`
- **Raw Verdict:** **`CLEAR_FOR_LIVE_SPEND`** (`P0: 0 | P1: 0 | P2: 0`)

All verification passes complete. Compiling the audit verdict.

**VERDICT: CLEAR_FOR_LIVE_SPEND**

**COUNTS: P0: 0 | P1: 0 | P2: 0**

**CLOSURE_CHECK**

| ID | Status | Evidence |
|---|---|---|
| P1-1 | CLOSED | Surrogate fully deleted: delta `r4_delta.patch:1001-2000` removes `_STAGE2_HELDOUT_CORPUS_SPLITS`, `_causal_lm_logits`, `_run_lora_recovery_and_nll_eval`, `--live-eval-lora` in entirety; `v5_hf_packer.py:4547` exposes only `--live-stage2-verify`; PEP-723 header `v5_hf_packer.py:1-10` drops `tokenizers`/`transformers` (cpu-basic cannot even import the old eval path); `run_live_stage2_verify` at `v5_hf_packer.py:4043+` emits `real_causal_lm_nll_ppl_status/lora_k1_recovery_status = "NOT_RUN_IN_STAGE2"` (receipt lines ~4180-4183); Stage-2 spec `hf_job_stage2_flavor="cpu-basic", 1/1h` (delta: `r4_delta.patch:~95`); `build_hf_job_command` `v5_hf_packer.py:4433` adds `--device cpu` for cpu flavors; README `sili_vertical/README.md:44` and both rendered card sets state `NOT_RUN_IN_STAGE2` (verified `rendered_cards/siliqwen4_v2_b2pro.README.md:52`, `rendered_cards_conv/...:51`). Stage-2 fits cpu-basic: streaming `verify_slqw_file_streaming` (`v5_hf_packer.py:1306`, 16 MiB chunks), SQNR bounded to ≤4 tensors / ≤4M elems (`_select_sqnr_candidates`, `v5_hf_packer.py:3733`), remote path pulls AT MOST 1 upstream shard with immediate eviction (`v5_hf_packer.py:3900-3960`); P0-2 abort preservation intact (`v5_hf_packer.py:4245-4256`). |
| P1-2 | CLOSED | `CrossShardScaleResolver` + `resolve_local_shards_with_index` + bidirectional prefetch/fetch verified at `v5_hf_packer.py:1918-2050` and `2148-2625`; both directions handled (scale-in-earlier-shard via `deferred_in_this_shard`/`prefetched_raw`, weight-in-earlier-shard via `fetch_companions` + `finally:` eviction); fail-closed `ST_SCALE_COMPANION_CROSS_SHARD`, `UNSCALED_U8_WEIGHT` (both torch `v5_hf_packer.py:2437` and stdlib `:2604`), `UNCONSUMED_WEIGHT_SCALE` repo-wide (`:2293`); `_RX_WEIGHT_SCALE_COMPANION` broadened with `_proj`/`scales` (`:1921`); symlink containment via `_resolve_hf_hub_cache_path` root check + `O_NOFOLLOW` walk (`:1188`, `:1253`); parity confirmed in `converged_v2_packer.py:399-560`, `:1255-1277`, `:3168+`, `:3741-3905`. |
| P2-1 | CLOSED | `expand_plan_command_argv` `v5_hf_packer.py:4347-4368`, wired in `launch_hf_jobs_batch:4460`; plan schema `track2b_hf_jobs_plan.v4` with `command_argv_mode: portable_home_template` (`hf_jobs_staging_plan.json:1-2`). |
| P2-2 | CLOSED | `cleanup_staging_repo_on_error=False` default + `upload_started` gate `v5_hf_packer.py:3181`, `:3622-3640`; `preserved_staging_repo_after_upload_start` event verified. |
| P2-3 | CLOSED | `extract_config_arch_fields` `v5_hf_packer.py:1418-1425` prefers `spec.moe_intermediate_size > 0` before dense `intermediate_size`. |
| P2-4 | CLOSED | 22 `_STRIP_PREFIXES` incl. `model.language_model.vision_tower.`, `mtp_head.` (`v5_hf_packer.py:655-676`; identical at `converged_v2_packer.py:1255-1276`). |
| P2-5 | CLOSED | `_can_use_torch_safetensors` checks both `torch`+`safetensors` (`v5_hf_packer.py:1925-1934`), used in `_iter_safetensors_streaming:2299` and SQNR `:3777`. |
| P2-6 | CLOSED | `LORA_UNSUPPORTED_TARGET` in `slqw4_native_runtime.py:795-806` and `validate_lora_sidecar_contract` `v5_hf_packer.py:2870-2900`; golden NVFP4 parity test in `tests/test_sili_vertical.py:2287+`. |

**FINDINGS:** None. No P0/P1/P2 issues found. (Informational only: Stage-2's 60m cpu-basic window must cover ~14.6 GiB staging pull + 1 upstream shard + uv torch install — feasible on 50 GB disk / 16 GiB RAM given streaming design, but the tightest schedule margin in the plan.)

**BUDGET_AND_PARITY:** Exact `Fraction` sums re-derived from `hf_jobs_staging_plan.json` items: Core-8F = (827+990+880+660+770+880+990)/200 = `5997/200` = $29.985 ≤ cap `2999/100` ✓; Full-10 = `5997/200 + 1925/200` = `3961/100` = $39.610 ≤ `3961/100` ✓; Core-8F reuse net (excl. goedel `99/20`) = `5007/200` = $25.035 → 2504¢ ✓. `v5_hf_packer.py` vs `converged_v2_packer.py` parity confirmed on all mapped sections (resolver, streaming, stage-2 verify, launcher, `$HOME` expansion); `converged_v2_registry.py:31-37` matches packer caps/prices. Cards: both 10-card sets carry `NOT_RUN_IN_STAGE2`, no surrogate NLL/PPL claims, no internal IDs (prose differs cosmetically between renderers; both honest).

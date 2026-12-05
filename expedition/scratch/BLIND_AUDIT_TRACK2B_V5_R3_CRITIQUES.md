# Blinded External Auditor Critiques — Track 2B `.slqw v5` + `A1..A4` + HF Jobs Runner (R3 Final Delta)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `profiles/council-router.md` / `H4` Strict Zero-Claude / Pareto Tier-P1 Panel (`select_pareto_model.py --task delta_audit --domain rl_ml --count 2 --json`; `0` Claude models, `0` Gemini external auditors, `0` `opencode-go`/`grok`, `$0.00` pre-spend audit only)
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_PASS` (`0` model/vendor/tier/CLI/host/user tokens across both prompt files: `PROMPT_PANEL_A.md` `9,313 B`, `PROMPT_PANEL_B.md` `9,355 B`)
- **Target Snapshot:** `Moissanite-Labs/sili-vertical` `feat/track2b-v5-adapters @ b2fbfe398534555c36fdc271ea66c707aaddba2d` (archived read-only via `git archive`; `repos/sili-vertical` untouched on `main @ d092a47bb4f4dd3ab76f980815afc452d8e2fa96`) + `$HOME/Projects/expedition/scratch/track2b_v2/` (`chmod -R a-w`, deleted post-verdict `SNAP_GONE=1`)
- **Sanitization Note:** Verbatim auditor outputs preserved below with only the local home prefix redacted to `$HOME` for leak-free archival.

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1 Eastern, Off-Peak)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480` (`route=PASS h4=PASS`, RO snapshot `chmod -R a-w`)
- **Telemetry:** `elapsed=258.8s`, `log=12,847 B`, `homing=UNCERTAIN p_fail=0.31 score=+0.39` *(CLI exited `rc=1` after writing full 124-line critique + `session_id` on read-only snapshot)*
- **Raw Verdict:** **`BLOCK_SPEND`** (`P0: 0 | P1: 2 | P2: 7` header / `8` itemized P2s)

# Adversarial R3 Pre-Spend Audit — Findings

**Scope:** read-only inspection of the snapshot under `$HOME/.cache/aletheia-snaps/track2b_v5_r3_audit/ro` (no writes, no network, no jobs).

---

## 1. Verdict

`BLOCK_SPEND`

## 2. Severity Counts

`P0: 0 | P1: 2 | P2: 7`

I found **no guaranteed Stage-1 crash** on the default HF Jobs container env (so no P0). I found **two P1 defects** that make the paid Stage-2 artifact misleading and can silently corrupt upstream-quantized weights. Both are cheap to fix before spend.

---

## 3. Prior R2 Closure Matrix

| ID | Status | Evidence |
|---|---|---|
| P0-1 cache symlinks | **CLOSED** | `v5:1098-1202` roots/resolver/evict; used at `2933, 2940, 3011, 3054, 3373, 3614, 3631, 3640`. Escape test `tests:2078-2086`. Local `--model-dir` remains strict `O_NOFOLLOW` (`2962, 1409, 1422`). Standalone identical `converged:388-478, 3100, 3109`. |
| P0-2 staging preservation | **CLOSED** | Gate is exactly `cleanup and staging and not stage_failed and uploaded and upload_dest and upload_dest != staging` — `v5:4144-4152`, `converged:3481-3489`. Stage-1 cleanup `v5:3259-3264`. CLI alias `v5:4431`. Test `tests:2088-2105`. |
| P1-1 real Stage-2 eval | **OPEN (P1)** | Real tokenizer `3334-3418`, real teacher `3584-3648`, full shapes `3732-3739` — but the "LM" is a 4-projection surrogate (see F-1). |
| P1-2 upstream scales | **PARTIAL (P1)** | Companion consumption/3-D amax/MXFP8-255 rejection exist `v5:1966-2003, 2057-2123, 2252-2303`; but cross-shard companions silently corrupt (see F-2) and NVFP4 global-scale semantics are unverified (P2-4). |
| P1-3 vision/MM/MTP stripping | **CLOSED** | Identical tuples `v5:637-658` / `converged:1241-1262`; no possible collision with `model.layers.*`. Residual name-shape gaps noted as P2-6. |
| P1-4 PLE routing + eviction | **CLOSED** | `v5:2341-2343`, `converged:2233`; exact `20,480,458,752*17/64 = 5,440,121,856` (`registry:389`, test `tests:1831-1832`); runtime name match `slqw4_native_runtime:764-771`; eviction verified `tests:2063-2077`. |
| P1-5 CUDA guard / OOM / FP32 E8 | **CLOSED** | Guard `1507-1551`, invoked pre-download `2920, 4010`; triggers on `HF_JOB_ID` even with `HF_JOB_FLAVOR` unset (`not flavor` branch `1520-1521`); OOM halving `1716-1724`; FP32 E8 `1687-1711`. |
| P2-1 absolute/portable paths | **PARTIAL (P2-1)** | See P2-1. |
| P2-2 A3 atomicOr priority / 255U | **CLOSED** | `cu:3354-3357` (`-18` checked before `-17`), 255 clamp `2985-2990/3029-3034`, `cu:3073/3394` for A4. Test `tests:1097-1112`. |
| P2-3 vectorized fd dequant + 4M cap | **CLOSED** | `v5:2705-2838`; E8 orientation is correct: `z @ E8_B` (`2831`) equals stdlib `Σ_r nibs[r]*E8_B[r][c]` (`codecs_ref:449`). Cap `2649-2665`. |
| P2-4 structured-only stage parse | **CLOSED** | `v5:4208-4229`, stderr deliberately unused. |
| P2-5 C11 zero-mutation | **CLOSED** | A3 CPU writes `tmp_out` then memcpy `1754-1766/1835`; A4 pre-validate `1937-1940, 1974-1980, 2131-2137`; tests `test_sili_vertical.c:685-765`. |
| P2-6 −0.0 / 1e-12 parity | **PARTIAL** | MXFP8 canonical `+0.0` `v5:2381-2383`; D4 FP64 tie-break `1662-1669`; not exhaustively proven for E8. |
| P2-7 moe_intermediate_size fallback | **PARTIAL (P2-3)** | Fallback exists `1383-1386` but silently uses dense `intermediate_size`. |
| P2-8 standalone budget/cost | **PARTIAL** | Totals correct: `$45.60 = 228/5 ≤ $46` (`plan:120-126`); standalone budget OK; but the serialized plan path is broken (P2-1). |

---

## 4. New / Remaining Findings

### P1 — F-1: Stage-2 "LM NLL/PPL/KL" is a 4-projection surrogate, not the model (claim defect)

**Where:** `v5:3528-3538` (target selection), `v5:3679-3706` (forward), `v5:3719-3725` (metrics), `v5:3907-3939` (receipt); mirror `converged:3018-3025, 3140-3157, 3320-3336`; README `43`.

**Trigger trace (the real cloud path):** `build_hf_job_command(stage=2)` never passes `--model-dir` (`v5:4288-4291`) → `run_live_eval_lora(model_dir=None)` (`4466`) → `_run_lora_recovery_and_nll_eval` → picks the first 4 tensors that are exactly `[hidden, hidden]` (`3529-3538`; for Qwen4 that is layer-0/1 `q_proj`/`o_proj`) → forwards:

```
h = embed(x)
for p in proj_names:                     # 4 projections, nothing else
    h_ctx = cumsum(rmsnorm(h)) / arange(1..T)   # causal prefix mean
    h = h + 0.25*SiLU(linear(h_ctx, p))
logits = linear(rmsnorm(h), lm_head)
```

There is **no attention, no RoPE, no MLP, no MoE, no layer stack**. The teacher logits come from the same surrogate fed real BF16 tensors, so `teacher_eval_nll` ≈ ln(vocab) and `final_eval_ppl` / `zeroshot_quant_kl_vs_bf16` / `final_delta_nll` (`v5:3919-3938`) measure a random residual network, not the checkpoint. The receipt nonetheless labels this `"eval_mode": "real_heldout_text_lm"` (`3908`) and writes it to `stage2_eval_receipt.json` (`4094-4097`), and README line 43 advertises "real held-out tokenized text NLL/PPL + KL-vs-BF16".

**Impact:** the single $6.00 H200 job (1.2 h, `registry:396-398`) produces a published artifact whose headline quality numbers are not the model's. This is exactly the "misleading/unsubstantiated evaluation claims" P1 category.

**Minimal fix (pick one):** (a) implement a real single-layer (or full) decoder forward with attention/RoPE/MLP over the actual `model.layers.*` tensors, or (b) rename the metric fields and README text to `proxy_*` / "projection-only diagnostic" and remove `eval_mode=real_heldout_text_lm`. Do not ship (a) partially.

---

### P1 — F-2: Cross-shard scale companions fall through to raw-U8 "weights" (silent weight corruption), and the fail-closed scan cannot see it

**Where:** per-shard key set/filter `v5:1961-1964`; fail-closed scan only over `keys_in_shard` `v5:1992-2003`; loaders keyed on same-shard companions `v5:1972, 1974, 2058, 2075, 2109`; silent U8 fallback `v5:2162-2166`; same structure in `converged:1972-2019, 2100-2110`.

**Trigger:** a safetensors index may place `…gate_up_proj` (U8/NVFP4 or F8 blockwise) in shard A and `…gate_up_proj_scale` / `…_scale_inv` / `…_blocks` companion in shard B (`model.safetensors.index.json` assigns tensor names independently; the packer builds the plan straight from `weight_map`, `v5:2942-2946`, `3616-3621`).

In shard A the condition `f"{name}_scale" in key_set` (`1975`) is **false**, and `f"{name}_scale_inv" in key_set` (`2157`) is **false**, so execution reaches:

```python
elif dtype == "U8":
    t = sf.get_tensor(name).to(torch.float32)   # 2163
    yield (name, norm_shape, "torch_f32", t)
```

i.e. the packed 4-bit code bytes (0–15) / FP8 code bytes are reinterpreted as FP32 values 0–255 and quantized into the archive. The fail-closed `UNCONSUMED_WEIGHT_SCALE` check does not fire because it iterates only `keys_in_shard` (`1993`) and requires `base_k in key_set` (`1999`) — in shard A the scale name is absent, and in shard B the base name is absent; `_RX_WEIGHT_SCALE_COMPANION` (`1874-1876`) also does not match `…proj_scale` (base must end in `_weight`/`.weight`).

**Impact:** catastrophic, silent weight corruption in the paid archive for any checkpoint that shards companions apart (modelopt/NVFP4 sharders commonly emit separate `weight_scale` tensors). The archive still passes CRC/SHA/Hygiene and uploads.

**Minimal fix:** build a repo-wide companion map from the index before streaming (not per-shard), require every `*_scale|_scale_inv|_blocks|_amax|_scale_2|outer_scale_denominator` to have its base in the same `allowed_names` set, and hard-fail `ST_SCALE_COMPANION_CROSS_SHARD` if `dtype=="U8"/"F8_E4M3"` is seen without its companion in the same file. Never allow the generic U8→float path for MoE/linear weights.

---

### P2 findings

**P2-1 — Serialized live plan cannot execute (`$HOME` not expanded).**
`plan:151` and `plan:559` emit `"$HOME/Projects/…/converged_v2_packer.py"` in **both** `dry_run_commands` and `live_commands`. `launch_hf_jobs_batch` calls `subprocess.run(argv)` with **no shell** (`v5:4339`), so `$HOME` is passed literally and `hf jobs uv run` cannot read the script. The `--live-batch` path is safe because it defaults to `str(Path(__file__).resolve())` (`4333`). Fix: use absolute paths in `live_commands`, and mark `$HOME` entries as documentation-only.

**P2-2 — Stage-1 deletes the staging repo when `upload_folder` raises after a partial/complete commit.**
`v5:3204-3218` sets `uploaded=True` only after return; `finally` gate `3259-3264` deletes when `pack_failed and not uploaded`. Any exception thrown after files landed (network drop, rate limit, one file failure) destroys the paid archive. Make deletion conditional on "repo was created this run AND no files were committed" (query `list_repo_refs`/commit first), or simply never delete on the error path once `staging_repo` was passed.

**P2-3 — `moe_intermediate_size` fallback is silently the dense FFN width.**
`v5:1383-1386`: when config lacks both `moe_intermediate_size` and `expert_intermediate_size`, it uses `intermediate_size`, writing a wrong expert width into the manifest/routing metadata. Fail closed or use `spec.moe_intermediate_size` only.

**P2-4 — NVFP4 global-scale math is a hardcoded magic constant with unverified `_scale_2` direction.**
`v5:2085` / `2263`: `outer_d = 2688.0 if has_amax else 1.0`; `v5:2089-2090` / `2267-2268` use `g_scale = global_mult / outer_denom` where `global_mult` is `_scale_2`. For modelopt-style checkpoints `weight_scale_2` is the *quantization* multiplier (`448*6/amax`), so dequant should divide by it, not multiply. With no `_scale_2`/`_amax` golden test in the repo, this is unproven; if inverted it scales every NVFP4 weight. Add a golden synthetic NVFP4 checkpoint test pinning the exact formula before any NVFP4 upstream target is packed.

**P2-5 — Local `--model-dir` snapshot symlinks are rejected twice.**
`v5:3355` accepts `local_tok.is_symlink()` then `3356` calls `_safe_read_regular_bytes` (O_NOFOLLOW), which rejects it; `resolve_local_shards` rejects symlinked index and shards (`1409, 1422`). Pointing `--model-dir` at `…/snapshots/<rev>` always fails. Either resolve under the trusted cache roots via `_resolve_hf_hub_cache_path` or document that `--model-dir` must be a real copy.

**P2-6 — Strip-prefix coverage gaps.** `v5:637-658` / `converged:1241-1262` cover `model.vision_tower.*`, `model.visual.*`, `mtp.*`, `model.mtp.*`, but not `model.language_model.vision_tower.*`, `mtp_head.*`, or `model.layers.*.mtp.*`. A differently named MTP/ViT block would be packed into the archive (bloat + unknown runtime tensors) instead of stripped. Add the `language_model`-nested variants.

**P2-7 — `use_torch` is decided without `safetensors`, so a torch-only env fails after paying for the staging pull.**
`v5:3576-3580` sets `use_torch=True` on `import torch` alone; the reader independently requires `safetensors` and silently yields `py_f32` (`2006-2012`). Teacher load then populates `teacher_py` (`3602`), but the missing-tensor check reads `teacher_torch` (`3644-3648`) → `STAGE2_TEACHER_UNAVAILABLE`. Fail-closed, but the $6 Stage-2 job downloads ~16 GB first. Align the two capability checks.

**P2-8 — LoRA artifact is not PEFT-loadable and the "K=1" label is inaccurate.** Torch path trains rank-8 AdamW adapters (`v5:3732-3750`) and saves `<full.tensor.name>.lora_A/.lora_B/.lora_scale` (`3764-3769`), constants `lora_scale=1.0`. Shapes are checkpoint-compatible, but no PEFT/runtime loader will consume these keys without a remap, and this is not "K=1". Rename or document the loader contract.

---

## 5. What I verified as genuinely sound (worth stating before spend)

- Budget arithmetic is exact and under cap: `228/5 = $45.60 ≤ $46` (`plan:120-126`); per-spec timeout/cost math `registry:211-222, 306-316`.
- Codec IDs agree across Python, runtime, and C headers: `1/3/4/8/9` (`codecs_ref:31-39`, `sili_vertical.h:25-29`, `converged:310-320`). The standalone's literal `(1,3,4,8,9)` in `converged:3024` is therefore correct parity, not a bug.
- E8_H64 dequant transpose is correct in both packers (`v5:2831`, `converged:2494`) and matches stdlib.
- A3 CUDA error priority and 255U clamp are correct (`cu:2985-2990, 3029-3034, 3354-3357`).
- Stage-1/Stage-2 disk eviction keeps peak disk bounded (~2× payload + one shard), well inside the 475 GB / 3000 GB runner disks.
- Stage-2 memory for the 35B is not an OOM risk: peak ≈ 12–14 GB FP32 on a 141 GB H200 with `vocab=248,320, hidden=2048`.

**Bottom line:** P0 count is zero, but P1-1 (misleading paid Stage-2 evaluation) and P1-2 (silent cross-shard scale corruption) are both spend-blocking under the stated rubric. Fix those two, and re-run only the Stage-2 metric path and the scale-companion path before authorizing the $36–$46 batch.

session_id: local-6a3f67db9f57b536752ba79cf47b8ad9ffcf46fe404557701b4e06d31ca01411

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1 Western)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file --max-turns 48 --time-limit 360`, `route=PASS h4=PASS`, RO snapshot `chmod -R a-w`)
- **Telemetry:** `rc=0`, `elapsed=141.0s`, `7` assistant turns (`read_file`-only, `0` bash/write), `log=408,393 B`, `homing=ORBITING p_fail=0.17 score=+0.66`
- **Raw Verdict:** **`BLOCK_SPEND`** (`P0: 0 | P1: 1 | P2: 2`)

## 1. Verdict: `BLOCK_SPEND`

## 2. Severity Counts: `P0: 0 | P1: 1 | P2: 2`

## 3. Prior R2 Closure Matrix

| Defect | Status | Evidence |
|---|---|---|
| P0-1 symlink cache | CLOSED | `v5_hf_packer.py:1140-1175` realpath + strict root containment + `O_NOFOLLOW` re-open; local `--model-dir`/`.slqw` still strict `O_NOFOLLOW` (`L1205-1240`); eviction contained `L1177-1203`; mirror parity `converged_v2_packer.py:424-460` |
| P0-2 staging preservation | CLOSED | `v5_hf_packer.py:4120-4127` delete gated on `(not stage_failed) and uploaded and upload_dest != staging_repo`; mirror `converged_v2_packer.py:3480-3488`; Stage-1 failure path only deletes never-uploaded repo (`v5:3270-3275`) |
| P1-1 real Stage-2 | PARTIAL | Real HF tokenizer from Hub (`v5:3352-3420`) and real BF16 teacher shards remote (`v5:3560-3610`) are genuine; but forward is a projection-only surrogate — see new P1 below |
| P1-2 scale companions | CLOSED | Fail-closed `UNCONSUMED_WEIGHT_SCALE` `v5:1982-1992`; NVFP4 amax/scale_2/outer_denom `v5:2060-2095`; MXFP8 `255`/E4M3-NaN rejection `v5:1738-1760, 1852-1860` |
| P1-3 prefix stripping | CLOSED | Identical `_STRIP_PREFIXES` `v5:637-657` vs mirror `:1241-1261` |
| P1-4 PLE routing + eviction | CLOSED | `D4_SHIFT256_H64` PLE routing `v5:2382-2385`; per-shard eviction in `finally` `v5:3170-3176` |
| P1-5 CUDA guard / OOM halving / FP32 E8 | CLOSED | Guard before any download `v5:1507-1552`; chunk-halving `v5:1700-1710`; FP32 E8 Voronoi + binary search `v5:1660-1697` |
| P2-1..8 | CLOSED | structured-only `parse_hf_job_stage` `v5:4211-4234`; `-18 > -17` priority `quant_kernels.cu:3354-3357` + `255U` clamp `:2971-2975`; 4M stdlib cap `v5:2656-2660`; `moe_intermediate_size` fallback `v5:656-658`; standalone fallback registry `converged_v2_packer.py:55-250` |

## 4. New / Remaining Findings

**P1 — Stage-2 "held-out LM NLL/PPL" is a projection-only surrogate, mislabeled as real LM evaluation.**
- `sili_vertical/src/sili_vertical/v5_hf_packer.py:3548-3552` selects at most **4** `[hidden,hidden]` tensors (`[:4]`); `:3606-3630` `_causal_lm_logits` is `embed → cumsum-prefix-average → ≤4 linear projections + 0.25·SiLU residual → RMSNorm → lm_head`. There is **no attention, RoPE, MLP, or MoE routing** — not the 35B model's forward pass. Identical in `converged_v2_packer.py:3196-3260`.
- Trigger: every live Stage-2 job (`build_hf_job_command` stage 2 emits no `--model-dir`, `v5:4284-4293`, so remote Hub path runs) writes `stage2_eval_receipt.json` with `eval_mode: "real_heldout_text_lm"` (`v5:3890`) and README.md:62-64 advertises "Stage-2 real held-out tokenized text NLL/PPL + KL-vs-BF16 evaluation" — the reported NLL/PPL/KL measure a 4-projection surrogate, not checkpoint LM quality.
- Impact: paid Stage-2 H200 spend ($ per plan, e.g. `81/8` USD for qwen4) buys an evaluation that substantiates a claim the artifact doesn't support. Fix: either implement the true causal forward (attention/RoPE/MLP/MoE) or relabel receipt/README as `surrogate_projection_nll`.

**P2 — Cross-shard F8 scale companions silently dequantize with scale 1.0.**
- `v5_hf_packer.py:1982-1992` fail-closed check only fires when the base weight is in the *same* shard; Case 5 (`:2127-2131`) decodes F8_E4M3 without `_scale_inv` at scale 1.0. A weight/scale pair split across shards would be silently mis-scaled. Same in mirror. Fix: track expected companion names across the full index and fail closed if a companion shard was never visited.

**P2 — Plan JSON embeds a literal `$HOME/...` script path.**
- `track2b_v2/hf_jobs_staging_plan.json:112` (and siblings) use `"$HOME/Projects/expedition/scratch/track2b_v2/converged_v2_packer.py"` via `_default_resolved_script_path(portable_home=True)`. `subprocess.run` does no shell expansion; if the HF Jobs runner doesn't expand `$HOME`, live (non-dry-run) script upload fails. Fix: use the absolute resolved path for live runs.

No P0 defects found; symlink containment, staging-repo preservation, and CUDA guards are correctly fail-closed on all audited paths.

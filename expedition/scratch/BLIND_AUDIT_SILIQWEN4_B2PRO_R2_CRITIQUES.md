# Verbatim External Blinded Audit Critiques — `SiliQwen-4` R2 Delta (`6b1eea66` + HF `f3cc7020` / `d787480d`)

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-b2pro-r2` (`#6472`), `SOP-11` / `SOP-11b`, **`H4` STRICT ZERO CLAUDE**, `0` Gemini external reviewers.
- **Snapshot:** `$HOME/.cache/aletheia-snaps/siliqwen4_b2pro_r2_audit/` (`chmod -R a-w` on all audited targets, `PYTHONDONTWRITEBYTECODE=1`, deleted + `rmdir`'d post-verdict).
- **Prompt Blindness:** Verified `0` hits for model/vendor/tier/CLI/SOP/council names across both prompt files.

---

## 1. External Auditor A — `qwen` CLI (`qwen4-max`)

- **Invocation:** `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`)
- **Execution:** `cli=qwen rc=0`, `elapsed=852.6s`, `21` turns, `78` read-only tool calls, `388,346 B` raw log.
- **Raw Verdict:** `NEEDS-FIX` (`0 P0 | 2 P1 | 7 P2`)

# Independent Adversarial Audit — Round 2 Delta (`793506b..6b1eea66`) + Live HF Artifacts

**Method:** static read-only audit; all files read in ≤450-line slices; all arithmetic re-derived by hand. No code was executed (no shell tool available in this session), so runtime measurements (cos/SQNR values, live long-ctx peaks) were verified for *grounding and consistency*, not re-measured. Weight binaries (`siliqwen4_b2.slqw`, LoRA, tokenizer, parquet) are not staged in the snapshot; their hashes were cross-checked across receipts, not recomputed.

---

## 1. Verdict

**NEEDS-FIX** — **0 P0 | 2 P1 | 7 P2**

The R2 engineering is substantially sound: real packed `uint8` KV, genuine sparse unpack, correct Block-4/RoPE/causal logic, exact layout arithmetic, genuine negative controls, validation-split selection gates, and clean hygiene. Two published-card defects block a PASS: a scratch-budget byte contradiction in the model card, and unreconciled 128K-total vs tested-laptop-usable-VRAM framing.

---

## 2. Blocking Findings (P0 / P1)

**P0: None.**

### P1-A — Model card claims `190 MiB recurrent/scratch`; the cited budget numbers are computed with `110.02 MiB`
- **Evidence:** `hf_model/README.md:112` ("`6.8724 GiB` weights + KV + `190 MiB` recurrent/scratch ≤ 7.80 GiB allocated … 128K `7.6933 GiB` alloc"); `siliqwen/siliqwen/siliqwen4_packed_engine.py:1622` (comment `# 62.02 MiB + 128 MiB = 190.02 MiB`); actual constants `siliqwen/siliqwen/siliqwen4_codecs.py:206` (`STATIC_SCRATCH_BYTES = 48 * MIB`) and `:210` (`CONSTANT_RECURRENT_BYTES = 65,028,096` = 62.02 MiB).
- **Mechanism:** 62.02 + 48 = **110.02 MiB**, not 190.02. Re-derivation: 128K alloc = 7,379,149,592 + 131072×5845 + 7,680 + 65,028,096 + 50,331,648 = 8,260,632,856 B = **7.6933 GiB** ✓ — i.e., the card's own GiB figures are only correct with 110.02 MiB, contradicting its "190 MiB" decomposition (80 MiB discrepancy). This is exactly the "contradictory byte counts" class the audit mandates flagging. Note the fix direction is forced: raising scratch to 128 MiB would push the with-cache 128K layout to 8,668,530,828 B > 8 GiB, destroying the `5.04 MiB free` claim — so the *text* is the wrong side.
- **Minimal fix:** correct `README.md:112` to "110 MiB recurrent/scratch (62.02 MiB recurrent + 48 MiB static)" and fix the stale comment at `siliqwen4_packed_engine.py:1622`.

### P1-B — `128K in 8 GiB` headline not reconciled with the tested RTX 3080 Laptop's 7.7087 GiB CUDA-usable / 7.5418 GiB initial-free VRAM
- **Evidence:** `hf_model/README.md:112` (128K total **7.9668 GiB**, 64K total **7.6100 GiB**, "≤ 8.00 GiB incl. 280 MiB CUDA ctx"; pending-verification note attributes the gap *solely* to the 0.15 tok/s throughput ceiling); `hf_dataset/README.md:102` ("Unlocks 128K in 8 GiB VRAM"); `siliqwen/scripts/run_brev_siliqwen4_build.sh:5`; vs `hf_model/rtx3080_8gb_nvml_bench.json:31` (`gpu_total_vram_gib: 7.7087`) and `:29` (`gpu_initial_free_vram_gib: 7.5418`).
- **Mechanism:** 7.9668 GiB (128K total) **exceeds the entire CUDA-usable VRAM of the showcased laptop** (7.7087 GiB); 64K total (7.6100) exceeds its initial free (7.5418). Only 32K (7.4316 total) fits the tested silicon as-delivered. The "fits 8 GiB" claims are nominal-8.00-GiB oracles (verified: selftest `fits_8gib_vram` uses `8 * GIB`, engine:1668), true only on a device exposing ≥7.97 GiB. The card publishes both numbers but never draws this conclusion, so a reader reproducing on the same 3080 Laptop would reasonably expect 64K/128K to work.
- **Minimal fix:** one explicit sentence in the Honest-Scope disclosure (and dataset Q5 row): "128K total 7.9668 GiB (and 64K total 7.6100 GiB vs 7.5418 GiB initial free) exceeds the tested laptop's 7.7087 GiB CUDA-usable VRAM; 32K–128K budgets are nominal-8-GiB oracles requiring a device with ≥7.97 GiB available."

---

## 3. Verification Checklist

*(P2-6/-7/-8 labels are explicit in code comments at engine:1749/1756/1764; remaining numbering is mapped from R2 hunk scope.)*

| Item | Disposition | Evidence |
|---|---|---|
| **P1-1** PLE cache/layout budget consistency | **PARTIAL** | Stale trio gone: grep `159.99\|139030\|5.05` clean in `siliqwen/`, `hf_model/`, `hf_dataset/`. Exact arithmetic verified: `8192×1056 + 40000×544 + 20,971,520×33//64 = 41,224,192 B = 39.31 MiB` (`build_qwen4_clusters.py:597-600`); 64K `7.7113 GiB / 295.68 MiB free`; 128K with-cache `7.9951 GiB / 5.04 MiB free`; max-ctx `131,977 / 137,179 / 139,029` (`hf_dataset/data/qwen4_slqw4ple_layout.json:59-75`); selftest pins all (`build_qwen4_clusters.py:792-798`). **But** new 190-MiB scratch contradiction remains → P1-A. |
| **P1-2** Real packed_q5 KV + sparse unpack + RoPE 3D→4D | **CLOSED** | Fake-quant import removed (patch L61); cache stores only `k_q/k_sc/v_q/v_sc` uint8 (`siliqwen4_packed_engine.py:1131-1147`), no BF16 mirror; sparse gather unpacks only `sel_idx ≤ 2051` (`:1185-1206`); 4D RoPE fix in both paths (`:1175`, `:1244`); parity exercised dense+sparse (`:1705-1728`). |
| **P2-1** KN 65,536-row FP64 chunking (Pass 1 & 2) | **CLOSED** | `siliqwen4_quant_packer.py:380-410` (Pass 1), `:448-472` (Pass 2): `c_lo/c_hi` global↔local overlap arithmetic exact, no off-by-one; `cur_row += s_len`; `sh_out = empty_like` preserves dtype/device; only FP64 summation order differs (ulp-level, within disclosed tolerances). |
| **P2-2** E8 unpack tiling `chunk_groups=16384` | **CLOSED** | `siliqwen4_codecs.py:2018-2031` (1M elems/chunk, ~48 MiB FP64 scratch); engine dequant mirrors it (`siliqwen4_packed_engine.py:344-356`). |
| **P2-3** `pack_state_dict_to_slqw4` `return_dq=False` | **CLOSED** | `siliqwen4_quant_packer.py:618`; SQNR/`max_rt` still computed per chunk (`siliqwen4_codecs.py:1871-1877`) → `rt_err ≤ 1e-9` gate non-vacuous. |
| **P2-4** Bench `det_3x_logits_sha_exact` + `host_rss_under_limit` | **CLOSED** | `bench_rtx3080_8gb_nvml.py:187` (real SHA comparison), `:213` (VmHWM ≤ 23 GiB), gates wired `:210-219`. |
| **P2-5** `--kv-cache-mode` plumbing | **CLOSED** | bench `:83,:123`; engine validation `:579-590`; CLI `:1847,:1870`. |
| **P2-6** Embed token/mmap OOB fail-closed | **CLOSED** | `siliqwen4_packed_engine.py:878-880` (vocab + mmap double bound); genuine neg control `:1749-1753`. |
| **P2-7** LoRA shape/rank/target/finiteness | **CLOSED** | `:798-831` (missing-B, unknown-target, 2D, rank>0 match, fan-in/out, finite A/B/scale); neg controls `:1764-1792`. |
| **P2-8** UE8M0 `0xFF → NaN` fail-closed | **CLOSED** | LUT NaN slot `:124`; MXFP8 dequant guard `:291-296`; encoder never emits 255 (`siliqwen4_codecs.py:1676-1682` clamp ±127); neg control `:1756-1761`. |
| **P2-9** Validation-split selection gates | **CLOSED** | `brev_build_and_eval_b2pro.py:833-834` (test vs val parquet, disjoint), `:925,:1014-1016` (PLE gate on `cal[:4]`), `:1135,:1187-1188` (LoRA keep on `cal[:4]`); held-out reporting unchanged; R1 behavior disclosed (`hf_model/README.md:214`). |
| **P2-10** `routed_codec_id` budget override | **CLOSED** | `siliqwen4_codecs.py:822,:849-858` (`BAD_ROUTED_CODEC` validation); passed at `brev_build_and_eval_b2pro.py:1353`; verdict `routed_codec: d4_shift256_h64` consistent. |
| **P2-11** `ple_mxfp8_proj` gate param + 7.82 cap | **CLOSED** | `eval_siliqwen4_gates.py:91-93,:102,:161,:174`; no stale 7.805 remains. |
| **P2-12** Launcher RTXPro6000 / release-dir / kv-selftest stage | **CLOSED** | `run_brev_siliqwen4_build.sh:15-16,:25,:147-148`; matches telemetry `instance_type`. |
| **P2-13** Layout selftest exact-value assertions | **CLOSED** | `build_qwen4_clusters.py:792-798` pins 41,224,192 / 39.31 / 7.7113 / 295.68 / 5.04 / 131977 / 137179; published JSON matches all. |

---

## 4. Non-Blocking Findings (P2)

1. **"≤4 MiB scratch" understates sparse-path scratch** — `siliqwen4_packed_engine.py:1156`, `hf_model/README.md:112`. Unpack output alone is 2051×2×256×2 B×2 = 4.01 MiB; GQA `repeat_interleave(rep=8)` (nq=16/nkv=2, `hf_model/config.json`) materializes `k_rep+v_rep ≈ 33.6 MiB` per query, plus O(T) indexer unpack (8 MiB at 128K). Fix wording to "~4 MiB unpack + ~34 MiB GQA expansion".
2. **O(T) scratch not modeled by the 48 MiB static constant** — `forward_logits` rebuilds `full_cos/full_sin` every step (`:1368-1371`; ~32 MiB BF16 held + ~100 MiB FP32 transient at 128K); per-query full-block FP32 RMS-norm/RoPE (`:1170-1183`). `STATIC_SCRATCH_BYTES=48 MiB` (`codecs.py:206`) is likely exceeded at 128K; the 109 MiB alloc margin probably still holds at bsz=1 but is unmeasured. Recommend a T-dependent scratch term or measured peaks before asserting 7.80 GiB at 128K.
3. **Negative-control / boundary coverage gaps** — no test trips `BAD_KV_CACHE_MODE` (`:584`) or `BAD_QSA_TOKEN_BUDGET` (`:591`); kv-selftest never crosses the default 2048 dense→sparse boundary (T=2048/2051/2052), nor T=1/3/4/5 prefills, nor packed-engine `use_cache=False` (only budgets 2048 & 16, `:1705-1728`). The 4 existing controls are genuine; block-boundary tail logic is statically sound (rem≤3 invariant holds).
4. **Published receipts contain curated fields no staged generator emits** — `STAGE1_VERDICT.json` `kv_cache_modes` / `gpu_payload_delta_explanation` (zero grep hits in `siliqwen/`; verdict writer `brev_build_and_eval_b2pro.py:1366-1394`); telemetry `packed_engine_brev_eval` vs generator `packed_engine_brev_smoke` (`:1441`), `bf16_max_delta_f0` vs `max_delta_f0` (`:1420`), `ple_only_..._4ch` vs `_est` (`:1433`). Values are all correct/consistent, but receipts are not byte-reproducible from the published pipeline.
5. **Reproduction command drifts from published receipt** — `hf_model/README.md:163` omits `--kv-cache-mode`; R2 default is `packed_q5` (`bench:83`) while the published bench JSON is bf16-era (no `kv_cache_mode` field) → published determinism SHAs not reproducible as written. Pin `--kv-cache-mode bf16` or re-issue the receipt with R2.
6. **"20.4 dB SQNR" NVFP4 claim has no staged evidence** — `hf_model/README.md:112`; kv-selftest gates only `cos > 0.990` (`:1809`), and its JSON output (which computes `k_nvfp4_sqnr_db`) is not published. Stage the kv-selftest receipt or gate the dB claim.
7. **`_lookup_ple_mmap` lacks the bounds hardening added to embed** — `:886-950` (esp. `:927,:939`): row ids from manifest metadata are unchecked; with `skip_preload_verify=True` (`bench:122`), corrupt metadata → negative Python indexing silently reads a wrong shard, or a short mmap slice silently resizes `raw_cat` (fails later via reshape, not a structured error). Add `0 ≤ rid < ple_total_rows` + shard/slice bounds mirroring `:878-880`.

---

## 5. Verified-Clean Highlights (evidence-backed)

- **Byte math:** 5,760 B/tok main KV (10×2×2×256×4.5/8), 85 B/tok indexer (10×34/4), 7,680 B tail (10×3×128×2), 5,845 total — *measured from real packed tensors* and pinned (`engine:1636-1652`); BF16 ref 23,040 B/tok ✓. E2M1 levels, unsigned-E5M3 scale LUT (bias 15, subnormals, max 122,880), zero/tiny-vector preservation (`:163-167`), sign/clamp handling all correct; nibble interleave round-trips exactly (`:176-194`).
- **Budget grounding:** `gpu_weights_35b = 7,379,149,592` == verdict `gpu_payload_bytes` (analytical 7,379,149,452 + 140 B int64-metadata delta, explained in verdict); `kv_cache_bytes()` sums real `numel×element_size` (`:1268-1290`); compression check non-tautological (`:1804`). 32K/64K/128K alloc 7.1582/7.3366/7.6933 GiB and totals 7.4316/7.6100/7.9668 GiB re-derived exactly.
- **Cross-JSON/card consistency:** every checked README number matches receipts — WT2 2.3359/10.3388 → 2.7422/15.5209 → 2.3703/10.7002 (+0.0344, +3.50%, KL 0.3617); PLE +0.00564 (2.047602→2.0532); KN FP64 2.72e-15 vs BF16 4.4375/0.19433/spot 1.81048; Zipf 98.13%; LoRA 11,173,776 B/10.66 MiB; archive 15,750,568,344 B/14.6689 GiB/2.2696 bpw/7.05×/7.22×; 55.52B/56.82B/1.305B; peaks 7.1561/7.1875 (3080) & 7.1641/7.2070 (Blackwell); RSS 8.12/6.92/9.50; NVML 68.73 W/504.73 J/tok/3.3649 Wh/16,252@92.21 Hz & 202.17 W/317.71 J/tok/2.1180 Wh/3,535@93.73 Hz; throttle `0x448 = 0x008|0x040|0x400(unknown)` correctly decoded; `overall_pass=false` honestly disclosed; diagnosis ladder/coherence/R²/eff-rank tables match `real_qwen4_ple_diagnosis.json` to the last digit; SHA-256 chains (archive/LoRA/tokenizer/diagnosis) consistent across all 4 manifests.
- **Hygiene:** zero host paths, zero internal tracking IDs, zero unintended "v1" model branding in either card (`.v1` schema tags and the public `feat/siliqwen4-bankai-8gb` branch name are legitimate); Apache-2.0 inheritance + upstream NOTICE complete; energy disclaimers present in every receipt.
- **Non-vacuity:** quant_packer's hardcoded `True` flags (`:1380-1384`) are guarded by preceding fail-closed `require()` checks (`:1344-1376`) — genuine.

**Bottom line:** fix the two card-level P1s (190 MiB scratch text; 128K-vs-7.7087 GiB framing) and re-issue; the engine, codecs, gates, and layout oracle themselves are fit for purpose, with the 7 P2s as follow-up hardening/hygiene.

---

## 2. External Auditor B — `vibe` CLI (`mistral-large-4-0`)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`)
- **Execution:** `cli=vibe rc=0`, `elapsed=116.5s`, `7` assistant turns, `30` `read_file` calls (`0` bash/write), `383,998 B` raw log.
- **Raw Verdict:** `PASS` (`0 P0 | 0 P1 | 3 P2`)

All evidence gathered and arithmetic independently recomputed. Final report:

# Round-2 Delta Audit Report

## 1. Verdict: **PASS** — `P0: 0 | P1: 0 | P2: 3`

All R2 arithmetic was independently recomputed and reproduces exactly: `gpu_add = 8192*1056 + 40000*544 + ⌊20,971,520*33/64⌋ = 41,224,192 B = 39.31 MiB`; 128K Q5-D4 free = `5.04 MiB` (5.0448); max ctx = `131,977 / 137,179 / 139,029`; 64K = `7.7113 GiB / 295.68 MiB free`; selftest budgets 32K/64K/128K alloc = `7.1582 / 7.3366 / 7.6933 GiB`, total-with-ctx = `7.4316 / 7.6100 / 7.9668 GiB` — all ≤ 7.80 GiB alloc / ≤ 8.00 GiB total, matching `qwen4_slqw4ple_layout.json`, both READMEs, and `STAGE1_VERDICT.json`. No stale `159.99 MiB`, `139030`, or `5.05 MiB` anywhere.

## 2. Blocking Findings (P0 / P1)
**None (0 P0, 0 P1).**

## 3. Verification Checklist
| Item | Disposition | Evidence |
|---|---|---|
| P1-1 PLE cache/layout budget consistency | CLOSED | `build_qwen4_clusters.py:597-620` recomputed = 41,224,192 B / 39.31 MiB / 5.04 MiB / 131,977 / 137,179; self-test assertions at `:793-800`; `qwen4_slqw4ple_layout.json` identical; `siliqwen4_ple_tokgroup.py:11-14` docstring updated |
| P1-2 packed_q5 KV, sparse unpack, 8 GiB integrity | CLOSED | `siliqwen4_packed_engine.py:1089-1230` stores only uint8 `k_q/k_sc/v_q/v_sc` + packed block-4 indexer + ≤3-tok BF16 tail; sparse path gathers only `sel_idx` (`unpack_nvfp4_kv(kq_all[..., sel_idx, ...])`); bytes/tok measured from real tensors = 5,845 (asserted `PACKED_Q5_BPT_EXACT`, `:1617`); budgets from real `.nbytes`-style accounting via `kv_cache_bytes()` and packed-sample byte counts (`:1595-1640`); 128K 7.9668 GiB vs 7.71 GiB RTX 3080 honestly framed as CPU-verified-only in `hf_model/README.md` |
| P2-1 KN 65,536-row FP64 chunking Pass 1 & 2 | CLOSED | `siliqwen4_quant_packer.py:380-475` chunked both passes, per-chunk overlap math consistent, energy sums preserved |
| P2-2 E8 tiled unpack / `return_dq=False` | CLOSED | `siliqwen4_codecs.py:2012-2032` (`chunk_groups=16384`); `siliqwen4_quant_packer.py:618` |
| P2-3 embed mmap bounds | CLOSED | `EMBED_TOKEN_OOB` / `EMBED_MMAP_OOB` guards, negative control in selftest |
| P2-4 LoRA sidecar hardening | CLOSED | shape/rank/target/finiteness checks; `LORA_BAD_SHAPE` / `LORA_NONFINITE` negative controls, `siliqwen4_packed_engine.py:797-835` |
| P2-5 UE8M0 0xFF fail-closed | CLOSED | LUT[255]=NaN + `MXFP8_UE8M0_NAN_SCALE` require; negative control passes |
| P2-6..P2-13 (bench gates, validation-split gating, shell preflight, cards) | CLOSED | `bench_rtx3080_8gb_nvml.py:82-84,212-219` adds `host_rss_under_limit`, `det_3x_logits_sha_exact`, `--kv-cache-mode`; `brev_build_and_eval_b2pro.py:925,1014-1017,1187-1198` gates PLE codec + LoRA keep on `cal_chunks[:4]`; `run_brev_siliqwen4_build.sh:146-149` runs `--kv-selftest` preflight; cards cross-consistent (SHA256SUMS, `overall_pass=false` with throttle `0x448`, `55.52B` vs `56.82B`, FP64 `2.72e-15` vs BF16 `4.4375`, R1 eval-split disclosure all present and honest; no "v1" model branding, internal IDs, or host paths) |

## 4. Non-Blocking Findings (P2)
1. **Stale comment** — `siliqwen4_packed_engine.py:1610` says scratch = "62.02 MiB + 128 MiB = 190.02 MiB"; actual constants (`siliqwen4_codecs.py:215-219`) are 62.02 + 48 = 110.0 MiB. Numbers used in budgets are correct; only the comment is wrong.
2. **E5M3 scale code 255** — `pack_nvfp4_kv`/`u_e5m3_lut_f32` treats byte 0xFF as finite value 122,880 rather than the OCP E5M3 NaN slot (unlike the UE8M0 guard). Pack/unpack are symmetric so round-trip is unaffected, but it deviates from strict E5M3fn semantics.
3. **Live bench JSON predates patch** — `rtx3080_8gb_nvml_bench.json` `gates` lacks the new `host_rss_under_limit` / `det_3x_logits_sha_exact` gate keys (logits SHA still recorded under `determinism_3x`); transparently disclosed in `hf_model/README.md`, so informational only.


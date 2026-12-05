# Verbatim External Blinded Audit Critiques — `SiliQwen-4` R3 Delta (`ed278771` + HF `d6649d93` / `716e9ce2`)

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-b2pro-r3` (`#6487`), `SOP-11` / `SOP-11b`, **`H4` STRICT ZERO CLAUDE**, `0` Gemini external reviewers.
- **Snapshot:** `$HOME/.cache/aletheia-snaps/siliqwen4_b2pro_r3_audit/` (`chmod -R a-w` on all audited targets, `PYTHONDONTWRITEBYTECODE=1`, deleted + `rmdir`'d post-verdict).
- **Prompt Blindness:** Verified `0` hits for reviewer model/vendor/tier/CLI/SOP/council names across both prompt files (`prompt_qwen.md`, `prompt_vibe.md`).

---

## 1. External Auditor A — `qwen` CLI (`qwen4-max`)

- **Invocation:** `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`)
- **Execution:** `cli=qwen rc=0`, `elapsed=645.2s`, `17` turns, `53` read-only tool calls (`36` `read_file`, `12` `grep_search`, `5` `glob`), `312,649 B` raw log.
- **Raw Verdict:** **`PASS`** (`0 P0 | 0 P1 | 3 P2`)

# Independent Adversarial Delta Audit — Round 3 (`6b1eea66 → ed278771`)

**VERDICT: PASS** — `P0: 0 | P1: 0 | P2: 3`

Read-only audit complete. All 11 prior findings genuinely closed; every published byte budget independently recomputed and matched to the last rounded digit. Three minor (P2) issues found, none falsifying a verified claim. Scope note: the `.slqw`/LoRA/`tokenizer.json` binaries are absent from this metadata-only snapshot, so their SHA-256 values were cross-checked for *string consistency* across documents (all agree) but not re-hashed; no code was executed (plan-mode/read-only).

---

## 1. Prior Round Closure Table

| ID | Status | Evidence (`file:line`) |
|---|---|---|
| **P1-1** 190→110.02 MiB | **CLOSED** | `siliqwen4_codecs.py:205-210` (`65,028,096 + 50,331,648 = 115,359,744 B`); `siliqwen4_packed_engine.py:1701`; `test_siliqwen4_torch.py:67`; `STAGE1_VERDICT.json:82`; `kv_selftest_receipt.json:78-80`; `hf_model/README.md:112`; `hf_dataset/README.md:106`. Zero live `190/190.02` refs (only the diff's own removed line `r2_to_r3_siliqwen.diff:527`). |
| **P1-2** nominal vs real VRAM | **CLOSED** | Override wired `siliqwen4_packed_engine.py:577,641-645` (clamp `[0,256]`), hot-slice `_load_gpu_weights`, cold mmap fallback `_fetch_expert_weights:1372-1387`; `bench_rtx3080_8gb_nvml.py:82,124,236`; profiles `engine:1750-1775`; both READMEs distinguish `8.00` oracle vs `7.7087/7.5418` (`hf_model/README.md:114-122`, `hf_dataset/README.md:106-112`). Exact math below. |
| **P2-1** sparse scratch disclosure | **CLOSED** | `engine:1212-1213` comment `~4.01/~32.05/~8 MiB` — recomputed `4.0058 / 32.046 / 8.000 MiB` ✓; `hf_model/README.md:112`. (Full-peak caveat → P2-b below.) |
| **P2-2** chunked RoPE + pop-and-cat | **CLOSED** | `_compute_rope_cos_sin:1080-1100`; `_run_qsa_layer:1102` (`cur_cos/cur_sin`); packed pop-cat `1185-1199`, bf16 `1273-1287`; position-only `forward_logits:1444-1447`. Correctness verified for prefill `slen>1`, decode `slen==1`, `past_len>0`, `use_cache=False`, both modes (see §4). |
| **P2-3** boundary/negative controls | **CLOSED** | Guards `engine:595,602`; neg controls `1888-1957` (9/9); boundary checks `1961-2034` (T=1/3/4/5, `use_cache=False`, T=2048/2051/2052); `test:84-87`; receipt `boundary_checks` 3/3, `negative_controls` 9/9. |
| **P2-4** generator↔verdict parity | **CLOSED** | `brev_build_and_eval_b2pro.py:1359-1408` (`kv_cache_modes`), `1430-1431` (+140 B delta), `1475-1476` (`bf16_max_delta_f0`), `1507` (`effective_bpw`); all shared values match `STAGE1_VERDICT.json` & `brev_build_telemetry.json` exactly. (Non-reproducible annotation keys → observation §3.) |
| **P2-5** quickstart command | **CLOSED** | `hf_model/README.md:171-180` uses `--kv-cache-mode bf16 --max-new-tokens 6`; bench default `packed_q5` (`bench:83`) ✓. |
| **P2-6** staged receipt + SQNR gates | **CLOSED** | `hf_model/SHA256SUMS:10` stages `kv_selftest_receipt.json`; gates `engine:2055-2058` (`k/v ≥20.0`, `ik ≥9.5`); `--kv-selftest` returns `0 iff passed` (`2106-2109`); `test:68-70`; receipt `20.439/20.437/9.982 dB` ✓. |
| **P2-7** PLE bounds hardening | **CLOSED** | `PLE_ROW_OOB`/`PLE_MMAP_OOB` both branches `engine:940-947,959-968`; `use_cache=False` leaves `ple_token_ctx` untouched (`908-912`); non-vacuous controls `1939-1957` hit real `require` lines. |
| **P2-8** E5M3 `0xFF` NaN sentinel | **CLOSED** | Finite LUT `[:255]` `engine:153`; pack clamp+`searchsorted` `max=254` (`164-171`) → **can never emit `0xFF`**; unpack reject `192-196`; control `1888-1894`. |
| **P2-9** verbatim 7-gate provenance | **CLOSED** | `rtx3080_8gb_nvml_bench.json` `gates` = exactly 7 keys (6 true, `nvml_telemetry_complete=false`); note `hf_model/README.md:155` + `STAGE1_VERDICT.json:73`; current script has 9 gates (`bench:209-218`, +`host_rss_under_limit`/`det_3x_logits_sha_exact`); raw `vm_hwm=9.4964≤23` ✓, `logits_sha256_exact=true` ✓. |

---

## 2. Findings by Severity

### P0 — None
### P1 — None

### P2 (3)

**P2-a — False arithmetic equation in dataset README.**
`hf_dataset/README.md:102` writes `` `110.02 MiB` = `62.02 MiB` recurrent + `48.00 MiB` static scratch + `280.00 MiB` CUDA ctx ``. The RHS sums to **390.02 MiB ≠ 110.02**. The CUDA ctx is *not* part of the 110.02 recurrent+scratch constant. Every other occurrence is correct (`hf_dataset/README.md:106`, `hf_model/README.md:112`, `codecs.py:205-210`, receipt:78-80), so no budget/gate is affected — this is an isolated mis-written equation.
*Minimal fix:* drop `+ 280.00 MiB CUDA ctx` from the `= 110.02` equality (state ctx separately, as line 106 already does).

**P2-b — `STATIC_SCRATCH_BYTES = 48 MiB` likely understated for the 128K sparse-QSA decode peak.**
`codecs.py:206`. The disclosed components are accurate (`4.01+32.05+8.00 = 44.06 MiB ≤ 48`; cat transient `32 ≤ 48`), but the *full* per-query peak at 128K is larger. Liveness arithmetic (real geometry `n_blk=32768`, `idx_hd=128`, bf16):
- Persistent: `blk_k_all` 8 MiB + new R3 `blk_cos_all`/`blk_sin_all` (`32768×64×2 B×2`) 8 MiB = **16 MiB**.
- `qwen4_rms_norm(blk_k_all[…])` (`engine:415-427`) fp32 temporaries over `32768×128`: `xf` 16 + `out` 16 + `out*(1+w)` 16 = **48 MiB transient**.
- Peak ≈ **64 MiB > 48 MiB** (also `k_sel/v_sel 4.01 + k_rep/v_rep 32.05 + blk_k 8 + persistent 16 ≈ 60 MiB` in the gather phase).

All published *fit* conclusions still hold: 168@128K+LoRA margin to the 7.50 GiB cap is `8,053,063,680 − 8,030,634,152 = 22,429,528 B = 21.39 MiB > 16 MiB` shortfall. Live 128K peak verification is already disclosed as pending.
*Minimal fix:* chunk the indexer RMS-norm/scoring (as E8 dequant already chunks at `engine:357`), or document the fp32 scoring temporaries + block-RoPE tables and size the constant accordingly.

**P2-c — Bench receipt echoes unclamped `--vram-experts`.**
`bench_rtx3080_8gb_nvml.py:236` reports `int(args.vram_experts …)` while the engine silently clamps to `[0,256]` (`engine:645`). `--vram-experts 300` (or negative) loads 256 (or 0) but the receipt claims 300. Boundary-input misreport only; default/valid paths unaffected.
*Minimal fix:* report `eng.vram_experts` (post-clamp) instead of the raw arg.

**Non-counted observations (disclosed / non-misleading):**
- *Generator↔receipt schema drift:* published `STAGE1_VERDICT.json` `kv_cache_modes` carries extra annotation keys (`kv_selftest_receipt`, `per_expert_bytes_35b`, `vram_experts_laptop_7p5gib_128k`, `vram_total_with_cuda_ctx_32k/64k_gib`, `rtx3080_receipt_schema_note`) and renames `verified_smoke_peak_vram_gib`→`verified_live_rtx3080_peak_vram_gib`; telemetry uses `ple_only_…_4ch` vs generator `_est` and omits `validation_nll_before/after`. All shared numeric values match exactly; the LoRA/PLE gate-provenance update is honestly disclosed (`hf_model/README.md:243`). Receipt is not byte-reproducible from the current generator, but no claim is falsified.
- *"29–48" prompt range* (`STAGE1_VERDICT.json:75`): exact union of Blackwell (29–48) + RTX3080 (34–48) receipts; the key attributes it to RTX3080 whose recorded min is 34. Labeling imprecision, numbers truthful.
- *pop-and-cat error path:* a mid-loop OOM loses popped KV tensors with `t_len` already advanced (`engine:1176-1199`); no caller recovers mid-forward (R2 had an analogous `t_len` inconsistency), so this is a non-recoverable-path robustness nit, not a regression.

---

## 3. Independent Arithmetic & Code-Path Checks

**Recurrent/scratch:** `GDN_FP32 30·32·128·128·4 = 62,914,560` + `GDN_CONV 30·8192·4·2 = 1,966,080` + `PLE_CONV 8192·9·2 = 147,456` = **65,028,096 B (62.015625 MiB)**; `+ 48 MiB (50,331,648)` = **115,359,744 B = 110.015625 → 110.02 MiB** ✓.

**Per-expert / payload:** `32,212,254,720/256 = 125,829,120` params × `17/64` (D4_SHIFT256 2.125 bpw) = **33,423,360 B = 31.875 MiB** ✓. Analytical GPU weights `7,379,149,452` + `35×4 B` int64 PLE metadata = **7,379,149,592** ✓ (verdict delta `+140` explained). CPU payload `5,440,121,856 (PLE) + 524,451,840 (embed MXFP8) + 2,406,481,920 (72 cold)` = **8,371,055,616** ✓. `39.31 MiB` cache = `8192·1056 + 40000·544 = 30,410,752` + MXFP8−E8 proj delta `10,813,440` = **41,224,192** ✓ (`tokgroup.py:88-98`); budget call `ple_mxfp8_proj=False + 41,224,192` correctly models MXFP8-proj+cache over the E8 base → free `5.04 / 34.05 / 44.36 MiB` ✓.

**KV:** `5,845 B/tok` (`5,760` NVFP4 + `85` Q5-D4) + `7,680 B` tail. `32K=191,536,640`, `64K=383,065,600`, `128K=766,123,520 B` ✓.

**`--vram-experts` totals (alloc / +280 MiB ctx / +LoRA 11,173,776 B), GiB — recomputed == receipt == both READMEs:**

| experts | 32K | 64K | 128K | 128K+LoRA |
|---|---|---|---|---|
| 184 | 7.1582 / 7.4316 / 7.4420 | 7.3366 / 7.6100 / 7.6204 | 7.6933 / 7.9668 / 7.9772 | **7.9772** |
| 168 (−510.00 MiB) | 6.6601 / 6.9336 / 6.9440 | 6.8385 / 7.1120 / 7.1224 | 7.1953 / 7.4687 / 7.4791 | **7.4791** |
| 160 (−765.00 MiB) | 6.4111 / 6.6846 / 6.6950 | 6.5895 / 6.8629 / 6.8733 | 6.9462 / 7.2197 / 7.2301 | **7.2301** |

184@128K+ctx+LoRA `8,565,407,912 B` fits nominal 8 GiB (margin 23.39 MiB) but **exceeds** 7.7087 usable; 168/160 fit `≤7.50 GiB` at 64K/128K incl. LoRA ✓. `fits_7p5gib_laptop*` flags in receipt match exactly (184: 32K true, 64K/128K false).

**Code invariants verified:** RoPE `rot_dim = 256//4 = 64`, `inv_freq` len 32 = `mrope_section [11,11,10]` sum ✓; positions exact in fp32 `<2^24` ✓; chunked path assigns `(p1−p0,64)` slices ✓; `expand` views broadcast correctly through `qwen4_apply_rope` (`rdim=c.shape[-1]`) ✓. Sparse `n_blk ≤ max_n_blk = t_len//4` so `blk_cos_all[:, :n_blk]` never over-slices; packed `topk(block_topk)` guarded by `n_blk>block_topk`, bf16 uses `min(block_topk,n_blk)` ✓. `use_cache=False` ⇒ `cache=None`, `start_pos=0`, `past_len` unchanged, `ple_token_ctx`/`ple_conv_state` untouched ✓ (boundary check asserts `past_len==0`, `total_kv_bytes==0`). E5M3 LUT monotonic `[0..254]`, code 254 = `1.75·2^16 = 114,688` max finite, 255 = NaN; pack `searchsorted` clamp 254 + tiny-vector guard ⇒ output `≤254` ✓; unpack rejects 255 before int64 LUT index ✓. PLE `rid` from `.tolist()` (Python int), uniform shards `128×1,250,028 = 160,003,584` ✓. Mock KV accounting exact: bf16/FP32 `18,432 B` vs packed `1,830 B` (`1,536 nibbles + 192 scales + 102 indexer`) ✓.

**Cross-doc consistency:** archive SHA `94ee72a8…`, LoRA SHA `35945eae…`, tokenizer SHA `acfb8b5f…`, diagnosis SHA `f4917298…` agree across README/verdict/bench/both SHA256SUMS ✓. PPL/NLL/KL (`10.3388/15.5209/10.7002`, `+0.0344`, `0.3617`), KN (`4.4375/0.19433/1.81048`), Zipf `98.13%`, A/B `10.012 vs 9.315`, diagnosis ladder (`9.916/10.0068/21.4216/3.321/9.2397/6.6959`), energy telemetry (both hosts internally consistent: `J/tok×tok = J_total`, `/3600 = Wh`, `/duration = W`) all match ✓. `config.json`/`generation_config.json` schema matches engine spec (vocab 248320, eos `[248046,248044]`, 184/72 experts, `vision_config` retained, `language_model_only`) ✓. **No host-path leaks** in `hf_model`/`hf_dataset` (only the provider label `massedcompute_RTXPro6000`) ✓.

---

## 2. External Auditor B — `vibe` CLI (`mistral-large-4-0`)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`)
- **Execution:** `cli=vibe rc=0`, `elapsed=56.9s`, `5` assistant turns, `22` `file_system.read_file` tool calls (`0` bash/write), `253,463 B` raw log.
- **Raw Verdict:** **`PASS`** (`0 P0 | 0 P1 | 0 P2`)

All batches read. I independently recomputed every byte figure before writing the verdict.

## Independent Arithmetic Verification (recomputed from scratch)

- `CONSTANT_RECURRENT_BYTES = 62,914,560 + 1,966,080 + 147,456 = 65,028,096 B (62.02 MiB)`; `STATIC_SCRATCH_BYTES = 50,331,648 B (48.00 MiB)`; sum `115,359,744 B = 110.02 MiB` — matches `kv_selftest_receipt.json` exactly; zero stale `190 MiB` anywhere (the old `190.02 MiB` comment in the diff was replaced).
- `per_expert_bytes = 33,423,360 B = 31.875 MiB`; 16 experts = `534,773,760 B = 510.00 MiB`; 24 experts = `802,160,640 B = 765.00 MiB`. Weights: 184→`7,379,149,592`; 168→`6,844,375,832` (6.3743 GiB); 160→`6,576,988,952` (6.1253 GiB) — all match receipt.
- 184/256 ctx totals (kv = N·5,845 + 7,680; +115,359,744 recurrent; +293,601,280 ctx; +11,173,776 LoRA): 32K `7.1582/7.4316/7.4420`, 64K `7.3366/7.6100/7.6204`, 128K `7.6933/7.9668/7.9772` GiB; free-vs-8GiB `582.02/399.36/34.05` MiB. 168 & 160 profiles at all ctx lengths match receipt and both README tables to 4 decimals; `fits_7p5gib_laptop_with_lora` true for 168/160 at 32K/64K/128K, false for 184 at 64K/128K — exactly as disclosed.

## Audit Report

**VERDICT: PASS** — `P0: 0 | P1: 0 | P2: 0`

### Prior Round Closure Table

| Item | Status | Evidence |
|---|---|---|
| P1-1 (190 vs 110.02 MiB) | CLOSED | `siliqwen4_codecs.py:205-210` (62.02+48.00=110.02 MiB); `kv_selftest_receipt.json` `recurrent_plus_scratch_bytes: 115359744`; both READMEs; no stale 190 |
| P1-2 (8.00 GiB oracle vs 7.7087/7.5418 laptop) | CLOSED | `vram_experts_override` wired in engine (`siliqwen4_packed_engine.py:640-645`, clamp, hot-order truncation, `_fetch_expert_weights` mmap cold fallback `:1368-1386`) and `bench_rtx3080_8gb_nvml.py:82,116`; both READMEs disclose nominal oracle vs real VRAM; byte math above exact |
| P2-1 | CLOSED | Sparse unpack disclosure comment engine `:1208-1209` + `hf_model/README.md` (~4.01/~32.05/~8 MiB at 128K) |
| P2-2 | CLOSED | `_compute_rope_cos_sin` chunked-4096 engine `:1080-1097`; sequential pop-and-cat KV engine `:1185-1196` (packed) and `:1272-1282` (bf16) |
| P2-3 | CLOSED | Selftest boundary checks T=1/3/4/5, 2048/2051/2052, `use_cache=False` + 9 negative controls incl. `BAD_KV_CACHE_MODE`/`BAD_QSA_TOKEN_BUDGET`; asserted in `tests/test_siliqwen4_torch.py:80-86` |
| P2-4 | CLOSED | `brev_build_and_eval_b2pro.py` telemetry carries bf16/zeroshot/final generations + renamed `bf16_max_delta_f0`; consistent with `STAGE1_VERDICT.json` |
| P2-5 | CLOSED | `hf_model/README.md` quickstart uses `--kv-cache-mode bf16 --max-new-tokens 6` to reproduce published SHAs |
| P2-6 | CLOSED | SQNR gates `k/v >= 20.0 dB`, `ik >= 9.5 dB` enforced in `passed` and tests; receipt 20.439/20.437/9.982 |
| P2-7 | CLOSED | `PLE_ROW_OOB` + `PLE_MMAP_OOB` requires in both `_lookup_ple_mmap` branches engine `:934-975`; negative controls 8/9 |
| P2-8 | CLOSED | `u_e5m3_finite_lut_f32[:255]`, `0xFF` NaN sentinel, pack clamp to code 254, unpack fail-closed `NVFP4_E5M3_NAN_SCALE` engine `:139-194`; negative control 3 |
| P2-9 | CLOSED | `rtx3080_8gb_nvml_bench.json` verbatim 7-gate, `overall_pass:false` honestly explained in README; updated script has 9 gates incl. promoted RSS/determinism gates |

### New Findings

None. Probes of RoPE position indexing/broadcasting, `use_cache=False` non-mutation, E5M3 LUT bounds, PLE mmap bounds, and cross-document arithmetic found no contradictions. `STAGE1_VERDICT.json`'s `gpu_weights_bytes: 7379149452` vs `gpu_payload_bytes: 7379149592` is the documented, explained `+140 B` int64-metadata delta, not an inconsistency.

### Key R3 Invariants Confirmed

`184/168/160` budgets verified at 32K/64K/128K with alloc/ctx/LoRA layers; `0xFF` never emitted by `pack_nvfp4_kv` and always trapped by `unpack_nvfp4_kv`; position-only RoPE eliminates the O(T) full-sequence rebuild; per-tensor pop-and-cat bounds the 128K concat transient to ~32 MiB inside the 48.00 MiB scratch budget.

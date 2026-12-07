# Blinded External Auditor Critiques (R2) — `Moissanite-Labs/sili-vertical` (`feat/eka1-a3-mla @ c680bacc`)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `SOP-14` / `SOP-24` / `profiles/council-router.md` / `H4` Strict Zero-Claude Pareto Tier-P1 Panel (`0` Claude models, `0` Gemini external auditors, `$0.00` CPU/local verification)
- **Blinded Prompt Verification:** `BLINDNESS_GREP_CLEAN` + `aletheia audit-check PROMPT_BLIND.md --safety-scan --include-host-hygiene PASS` (`0` model/vendor/tier/CLI/prior-verdict tokens in `PROMPT_BLIND.md`, `8,619 B` / `60 L`, `sha256:e9c0f806012a1c7399c597fd835392281ce0dc3278dfb86ee54dc83188b60ee6`)
- **Target Snapshot:** Read-only (`chmod -R a-w`) isolated `git archive` export of `feat/eka1-a3-mla @ c680bacca7f466339cac1a7bdfcb908af77704db` (`26` tracked files, `33,033 L`) + `diff_r1_to_r2.patch` (`1,856 L`, `sha256:da4db582b333687ba0e38bd81d2893ddfafd7d711ec30f8721e2bd96d3c87e72`) + `diff_main_to_r2.patch` (`7,221 L`, `sha256:60d8c76b9b6a6e7e5a4138ef45d860a9324fb5690e12e20bf50b6d232701c7fa`) + `SILI_EKA1_R2_CLOSURE_RECEIPT.md` (`62 L`, `sha256:4d61d28936d88179812aea3c12d695efe9c85d309419a26bb79772f10e2d795e`) in `$HOME/.cache/aletheia-snaps/sili_eka1_r2_audit/`, deleted post-verdict (`SNAP_GONE=1`).

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 600 --cwd <ro-snap>` (`hermes chat --query-file PROMPT_BLIND.md --oneshot -Q --max-turns 48 --run-budget 600 --in <ro-snap> -m deepseek/deepseek-v4.1-flash-1017`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=1` (post-output exit after emitting full critique & `session_id`), `elapsed=269.3s`, `log=12,640 B` / `97 L` (`sha256:3c445c570f622cade3db751461daba92167b7dd9437a9beaea482b5d7f3dc9a3`), `homing=ORBITING p_fail=0.25 score=+0.49`
- **Raw Verdict:** **`FIX_REQUIRED`** (`P0=0 | P1=1 | P2=5`)
- **Host Cross-Check Disposition:** **`FIX_REQUIRED` (`P0: 0 | P1: 1 | P2: 5`)** — **`P1-A`** (`write_slqw5_eka1` at `eka1_adapter.py:2391-2399` checks `"router_bias"`/`"router_weight"` instead of `"LATENT_MOE_ROUTER_BIAS"`/`"LATENT_MOE_ROUTER_WEIGHT"`, leaving router dtype enforcement & derivation dead on production entries and `nc_24` vacuous) **LIVE-REPRODUCED on host**; all **`5` `P2`s (`P2-A`..`P2-E`) LIVE-REPRODUCED on host** (plus standalone `arch=None` defaulting `num_layers=0`).

```text
VERDICT: FIX_REQUIRED

COUNTS: P0=0 | P1=1 | P2=5

Scope note: this was a static, read-only review (no shell/build/Lean execution permitted). I verified code paths and test logic textually; I could not independently reproduce the receipt's ASan/SASS/Lake/digest results, and only Theorem 18 + VerifyAxioms were read in full (the rest of CausalEndocrineGate.lean was not exhaustively scanned for `simp`/`omega`).

1. CLOSURE VERIFICATION MATRIX

P1-1 Packer -> Adapter -> Loader E2E — PASS for the packer path, with one metadata gap
- run_live_pack emits per-tensor `codec`/`codec_id`/`placement`/`shape` and `upstream_dtype` (v5_hf_packer.py:4395-4407), `codec_histogram` (4438-4445), and the three layer-index blocks (mla_ext 4491-4507, latent_moe_ext 4550-4565, mamba2_ext 4588-4596).
- `mla_ext.compressed_kv_elems_per_tok_per_layer` = kv_lora_rank + qk_rope_head_dim (4454, 4501); header override n_global/n_ssm/global_head_dim at 4487-4490.
- `header_contract` is byte-for-key identical to `HEADER_ABI_CONTRACT` (compare v5_hf_packer.py:4598-4612 with eka1_adapter.py:126-139); no key collision in `routing_descriptor()` (slqw4_native_runtime.py:2896-2907).
- Router truthfulness on the packer path: BF16 -> lossless_upcast, F32 -> exact_copy, absent -> NOT_OBSERVED (4522-4549). E2E tests assert exact histogram, placements and header equality (tests/test_sili_vertical.py:2349-2390; F32 control 2415-2421; tests/test_eka1_adapter.py:646-682) — these are non-vacuous.
- Gap: 4-D MXFP4 `*_blocks` expert tensors get no `upstream_dtype` because the expert-name fallback looks up `"{t_name}_blocks"` on the already-decomposed name (v5_hf_packer.py:4390-4394), while the header key is `base_name + "_blocks"`. P2-1 finding below.

P1-2 Loader fail-closed mla_ext — PASS
- Requires key (slqw4_native_runtime.py:2840-2844), object (2846), exact ints (2847-2855), exact bool `global_k_eq_v`/`rotary_interleaved` (2856-2857), `comp_elems == kv_rank + rope_d == g_hd == header.global_head_dim`, `n_global > 0`, `g_kvh == 1`, 0x25 mask (2858-2874), plus `n_global+n_ssm <= num_layers` (2826-2834). Negative controls exist (tests/test_sili_vertical.py:2423-2447).

P1-3 Standalone strict JSON/header parity — PASS
- `_reject_dup_keys`, `allow_nan=False`, `parse_constant`, bounded ints, CR rejection, underflow heuristic, OverflowError-safe float, exact bool/int separation: v5_hf_packer.py:178-234. Underflow rejects `1e-999` but permits `0`, `0.0`, `-0.0` because the mantissa scan only sees nonzero digits (v5_hf_packer.py:210-215; codecs_ref.py:182-187). Isolated `-I -B` subprocess covers all codes (tests/test_sili_vertical.py:2449-2502).

P1-4 n_global_attn_layers > 0 across C11/Python/Lean — PASS
- C11: csrc/slqw_mmap.c:231-240. Python parse: codecs_ref.py:850-854; writers: 902-913 and 1018-1031. Standalone: v5_hf_packer.py:564-568 and 601-612. Loader: slqw4_native_runtime.py:2839-2874. Adapter read: eka1_adapter.py:2777-2789 and manifest 2608-2647; config-level guard `n_mla_layers > 0` at 641-645.
- C test rejects both n_global=0 and n_global+n_ssm>num_layers (csrc/test_sili_vertical.c:627-639); Python rejects the same (tests/test_sili_vertical.py:1744-1773; tests/test_eka1_adapter.py:1536-1559).
- Lean Theorem 18 contains exactly `(0 < 6) ∧ (0 < 320) ∧ (6 + 23 + 23 = 52) ∧ (6 + 23 < 52)` with matching hole count (lean/CausalEndocrineGate.lean:947-971); VerifyAxioms lists 18 prints (lean/VerifyAxioms.lean:4-21). No `sorry`/`native_decide`/`simp`/`omega` in the Theorem-18 block.

P2-1 Overflow-safe layer sum — PASS
- `(uint64_t)n_global + (uint64_t)n_ssm > (uint64_t)num_layers` (csrc/slqw_mmap.c:228); Python writers/parsers use unbounded ints (codecs_ref.py:845-849, 909-913, 1027-1031). Per-spec arch and 40-layer fixtures present (tests/test_sili_vertical.py:1683-1688, 1772, 3884).

P2-2 Config coercion — PARTIAL
- Strict u32 `num_hidden_layers`/`hidden_size`/`vocab_size`/experts/top_k and bounds (v5_hf_packer.py:1573-1631); `rope_theta` finite and > 0 (4460-4461); MLA/LatentMoE/Mamba dims checked > 0 (4455-4459, 4517-4521, 4583-4587). But `rope_scaling` is only checked to be a dict (4462-4464) and is serialized verbatim; factor/beta/mscale types are not bounded on this path (the adapter's `from_hf_config` does bound them, eka1_adapter.py:709-720, 749-758). P2 finding.

P2-3 Unified MXFP8 codec — PASS
- Canonical implementation codecs_ref.py:1492-1541; delegation at eka1_adapter.py:2123-2130, slqw4_native_runtime.py:2927-2928, v5_hf_packer.py:493-538/3260/3267. NaN rejection covered (tests/test_eka1_adapter.py:1526-1534).

P2-4 Interleaved MLA RoPE — PASS
- In-place adjacent pairs `[x0', y0', ...]` with `cos[i]/sin[i]` (eka1_adapter.py:3006-3015); half-split unchanged (3016-3018). `pos=0` identity asserted for both modes (tests/test_eka1_adapter.py:735-740), exact formula checks and dead-branch check (745-754), independent per-head reference for both modes (380-444, 792-797).

P2-5 write_slqw5_eka1 dtype enforcement + observed router derivation — FAIL (P1 finding)
- Generic `ALLOWED_WEIGHT_DTYPES` check works (eka1_adapter.py:2386-2390), but router-role checks compare against `"router_bias"`/`"router_weight"` (2391-2399), while the classifier emits `"LATENT_MOE_ROUTER_BIAS"`/`"LATENT_MOE_ROUTER_WEIGHT"` (1240, 1256; consumed at 1478-1481). The observed-dtype sets are therefore always empty, and `build_v5_manifest_extensions` falls back to hardcoded BF16/F32 (1010-1011). The `nc_24` control fabricates the non-production role string (tests/test_eka1_adapter.py:1581-1596), so it passes without exercising real entries.

P2-6 Removed D4_4D4STAR gcd=64 exemption — PASS
- Strict `(linear_gcd % align) == 0` for every codec (v5_hf_packer.py:1170-1184); negative control at tests/test_sili_vertical.py:2522-2526.

P2-7 Resolver prefetch, JSON parity, neg-count floor — PASS
- eka1 resolver rejects leftover `prefetched_raw` (eka1_adapter.py:2055-2061); packer resolver likewise (v5_hf_packer.py:2319-2325); eka1 JSON has underflow + 4096-digit guards (285-296); floor `>= 95` (tests/test_sili_vertical.py:3570). Tests at tests/test_sili_vertical.py:2528-2535 and tests/test_eka1_adapter.py:1602-1615.

2. P0 FINDINGS
None.

3. P1 FINDINGS

P1-A: `write_slqw5_eka1` router dtype enforcement/derivation is dead code and its negative control is vacuous
- Where: src/sili_vertical/eka1_adapter.py:2391 (`ent.role == "router_bias"`), :2398 (`ent.role == "router_weight"`) vs classifier roles at :1240 (`LATENT_MOE_ROUTER_WEIGHT`) and :1256 (`LATENT_MOE_ROUTER_BIAS`); defaults at :1010-1011; test at tests/test_eka1_adapter.py:1581-1596.
- Mechanism: real `TensorPlanEntry.role` values never match the writer's strings, so `obs_router_w_dtypes`/`obs_router_b_dtypes` stay empty. `build_v5_manifest_extensions` then always reports `router_weight_upstream_dtype="BF16"` and `router_bias_upstream_dtype="F32"`. A genuine F32 router weight written through the canonical adapter path is falsely labeled BF16 with `BF16_to_FP32_RAW_lossless_upcast`; the `ERR_ROUTER_BIAS_DTYPE` guard never fires for production entries either. `nc_24` uses synthetic role strings that exist nowhere in the classifier, so it is masked.
- Impact: false provenance metadata in archives produced by the primary `Eka1MLALatentMoEAdapter`/`write_slqw5_eka1` pipeline (the P2-5 closure claim is not met). Packed bytes remain exact FP32, so this is metadata integrity rather than weight corruption; downstream routing decisions are not changed. The run_live_pack E2E path is unaffected and remains truthful.

4. P2 FINDINGS

P2-A: 4-D MXFP4 expert tensors omit `upstream_dtype` in run_live_pack manifests
- Where: src/sili_vertical/v5_hf_packer.py:4390-4394; emitted name construction at 2607-2634.
- Mechanism: for `*_blocks` expert slices the emitted name is `base.expert_e`; the fallback tries `observed_dtypes["<base>.expert_e_blocks"]` instead of `observed_dtypes["<base>_blocks"]`.
- Impact: per-tensor `upstream_dtype` (a P1-1 item) is absent for MXFP4 expert tensors; archive still verifies because the field is optional (eka1_adapter.py:2677).

P2-B: Generic v5 writer output is rejected by the generic v5 verifier
- Where: src/sili_vertical/codecs_ref.py:917-937 (manifest omits `codec_histogram`) vs src/sili_vertical/eka1_adapter.py:2719-2723 (unconditional requirement).
- Mechanism: `write_slqw5_archive_py` never emits `codec_histogram`; `read_and_verify_slqw5` requires it for every archive.
- Impact: any non-empty archive produced by the canonical writer fails `SLQW_BAD_MANIFEST` unless the caller manually supplies `extra_manifest={"codec_histogram": ...}`; existing tests only parse those archives' headers, so the gap is untested.

P2-C: `Slqw5ArchiveLoader` validates less than its docstring claims
- Where: src/sili_vertical/slqw4_native_runtime.py:2819-2825 (only `architecture`/`tensors`), 2904-2906.
- Mechanism: no equality check of manifest `v5_ext` against the header, and no presence/consistency check for `latent_moe_ext`/`mamba2_ext` layer indices; only `mla_ext` is enforced.
- Impact: metadata can disagree with the authoritative header while loading succeeds; functionally routing uses header values, so severity is limited.

P2-D: `rope_scaling` is not type/bound-validated on the packer path and is serialized verbatim
- Where: src/sili_vertical/v5_hf_packer.py:4462-4464, 4505.
- Mechanism: only `isinstance(dict)` is enforced; `factor`, `beta_fast`, `beta_slow`, `mscale` may be strings/negatives and still enter `mla_ext`.
- Impact: malformed provenance metadata in EKA-1 manifests; consumer-side strict parsing (adapter) would reject such a config, creating a packer/accepted-archive asymmetry.

P2-E: Standalone writer silently defaults an invalid SKU instead of failing closed
- Where: src/sili_vertical/v5_hf_packer.py:613 (`{1:...,2:...,3:...}.get(sku_id, "B2")`) vs package `require(sku_name is not None, ...)` at codecs_ref.py:914-915.
- Mechanism: a caller-supplied invalid `sku_id` yields a manifest claiming `"B2"` while the header carries the invalid value, deferring rejection to `sv_slqw_open`.
- Impact: standalone-vs-package divergence; fail-open metadata, fail-closed at read time.

5. FRESH ADVERSARIAL CHECKS & PUBLIC HYGIENE

- C11 header/open path: bounds checks are overflow-safe (`u64_range_valid`, csrc/slqw_mmap.c:27-35); manifest/payload layout strictly validated (249-272); TOCTOU inode/size re-check (324-331); zero padding verified (341-349); mmap slices re-validated in C before `string_at` (native_bridge.py:229-233). No OOB found.
- ctypes ABI: `SvSlqwHeader` field order matches `sv_slqw_header_t` including natural 8-byte alignment; fields are filled by name from on-disk offsets, so the struct padding does not corrupt parsing.
- JSON underflow edge cases: `0`, `0.0`, `-0.0`, `0e-999` accepted; `1e-999`, `1e-400`, `9.9e-999` rejected in all three implementations. No `float("-0.0")` false positive found.
- Boolean/int separation: exact-type guards used throughout (`type(...) is int/bool`), including `rotary_interleaved` and `global_k_eq_v`.
- `_quantize_tensor_bytes` FP32_RAW path does not itself reject NaN/Inf (v5_hf_packer.py:3263-3265); other codecs do. Not exploitable without a poisoned upstream F32 tensor; noted as residual hardening, not counted.
- CUDA kernels untouched by the R2 delta (diff_r1_to_r2.patch touches 9 files, none `.cu`); register/spill claims are outside this static review.
- Public hygiene: LICENSE is the full 201-line Apache-2.0 text; README badge and relative links (`./LICENSE`, `csrc/`, `src/sili_vertical/*.py` including `center2_runtime.py` and `tensor_tile_ic.py`, `lean/`, `bench/bench_cold_warm_laptop.py`, `bench/bench_e2e_slqw4_3pass.py`, `tests/`) resolve to files that exist in `snap/`; no `/home/`, `/Users/`, secrets, or internal tracking IDs found in the inspected files; no bare `assert` statements observed in inspected `src/`, `csrc/`, or `tests/` files. (Exhaustive 26-file scanning was not possible within the iteration budget.)

Bottom line: the four P1 closures are implemented and, for the packer path, tested non-vacuously. The one blocking defect is P2-5: the writer's router-dtype enforcement/derivation never matches real classifier role strings, producing false router provenance and a vacuous `nc_24` control. Fix by matching `"LATENT_MOE_ROUTER_WEIGHT"`/`"LATENT_MOE_ROUTER_BIAS"` (or normalizing roles), defaulting `router_bias_upstream_dtype` to `NOT_OBSERVED`, and rebuilding `nc_24` with classifier-produced entries; then address P2-A/B/C/D/E before public push.

session_id: local-860f123ced0030ef5a24878d97cb7d504c4fad3a195c20a38e2d1a86ddedd5f9
```

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360 --cwd <ro-snap>` (`--enabled-tools read_file`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=136.7s`, `16` reasoning turns, `43` effects (`Searching for relevant tools`, `file_system.read_file`, `0` writes/shells), `raw_log=457,219 B` (`sha256:85603e0f4ae7f885a8c7658e0ec07274d145027063cd55b7a254e2cec1559c43`), `extracted=5,211 B` / `33 L` (`sha256:96dfc77a1126d4be679e5162586c4972e1fd6489bec7f98a353d9a476689ccc5`), `homing=ORBITING p_fail=0.17 score=+0.66`
- **Raw Verdict:** **`CLEAR_FOR_PUBLIC_PUSH`** (`P0=0 | P1=0 | P2=0`)
- **Host Cross-Check Disposition:** Verified `P1-1..P1-4` and `P2-1..4, 6..7` accurately against source, but missed the `write_slqw5_eka1` `"router_bias"`/`"router_weight"` vs `"LATENT_MOE_ROUTER_*"` role mismatch caught by Panel A and live-reproduced on host.

```markdown
All verification points have been checked directly against source. Emitting the audit result.

- `VERDICT: CLEAR_FOR_PUBLIC_PUSH`
- `COUNTS: P0=0 | P1=0 | P2=0`

## 1. CLOSURE VERIFICATION MATRIX

**P1-1 (Packer↔Adapter↔Loader E2E):** VERIFIED. `v5_hf_packer.py:4149-4650` (`run_live_pack`) emits per-tensor `codec`/`codec_id`/`placement`/`upstream_dtype` (L4385-4398), `codec_histogram` (L4434), `mla_ext.compressed_kv_elems_per_tok_per_layer` (L4472), `layer_indices` for all three exts (L4471, L4516, L4556), truthful observed router dtypes (`BF16→BF16_to_FP32_RAW_lossless_upcast`, `F32→F32_to_FP32_RAW_exact_copy`, else `NOT_OBSERVED`, L4519-4538), and a `header_contract` identical to `eka1_adapter.HEADER_ABI_CONTRACT` (L137-153, asserted equal at `tests/test_eka1_adapter.py:647`). `read_and_verify_slqw5`/`_validate_slqw5_manifest` (`eka1_adapter.py:2647-2738`) and `Slqw5ArchiveLoader.__init__` (`slqw4_native_runtime.py:2781-2878`) accept it; `routing_descriptor()` keys exts by name — no collision. Standalone fallback (`v5_hf_packer.py:124-640`) mirrors all constants/helpers with no missing names; `require_finite_float` uses `type(val) in (int, float)` which rejects `bool`. E2E tests non-vacuous, BF16+F32 router inputs (`test_eka1_adapter.py:600-660`, `test_sili_vertical.py:1666+`).

**P1-2 (Loader fail-closed mla_ext):** VERIFIED. `slqw4_native_runtime.py:2836-2875` requires `"mla_ext" in manifest`, exact-int `kv_lora_rank`/`qk_rope_head_dim`/`compressed_kv_elems_per_tok_per_layer`/`global_kv_heads`/`global_head_dim`, exact-bool `global_k_eq_v is True` and `rotary_interleaved` (`type(...) is bool` via `require_exact_bool`), `n_global_attn_layers > 0`, `n_global + n_ssm <= num_layers`, all raising `SLQW_BAD_MLA_CONTRACT`.

**P1-3 (Standalone strict JSON parity):** VERIFIED. `v5_hf_packer.py:230-256` standalone fallback mirrors `codecs_ref.py:165-205`: dup-key hook, `allow_nan=False` via `parse_constant`, `parse_float` rejecting overflow (`1e999`) and underflow-to-0 (`1e-999`, mantissa-digit heuristic allows literal `"0"`/`"-0.0"`), `<=4096` int digits, `b"\r"` rejection, `OverflowError`-safe `require_finite_float`, strict bool/int separation. Negative controls exist in `tests/test_sili_vertical.py` and `nc_25` (`test_eka1_adapter.py:1612-1625`).

**P1-4 (n_global>0 everywhere):** VERIFIED. C11 `slqw_mmap.c:228-238` (uint64 overflow-safe sum + MLA 0x25/ghd>0/n_global>0); `codecs_ref.py:845-852, 909-914, 1041-1046`; packer standalone `:553-558`; `slqw4_native_runtime.py:2818-2821, 2843`; `eka1_adapter.py:2589-2605`; Lean Thm 18 `CausalEndocrineGate.lean:936-973` with exact witnesses `(0<6)∧(0<320)∧(6+23+23=52)∧(6+23<52)` proved by `nat_lt_of_add_eq ... rfl` (no sorry/native_decide/omega/simp); `VerifyAxioms.lean` prints all 18 declarations. C11 + Python negative controls present (`test_sili_vertical.c:641-656`, `test_sili_vertical.py:1751-1782`, `nc_23`).

**P2-1..7:** All VERIFIED at cited sites — overflow-safe layer sum (C11 `:228`, Python parse/write/loader/adapter); `rope_theta` via `require_finite_float` + `> 0.0` (`v5_hf_packer.py:4447-4449`) and `_require_u32_cfg_int` strict u32/bool-rejecting config extraction (`:1559-1577`); unified `pack/unpack_mxfp8_g32_py` in `codecs_ref.py:1490-1541` with delegation in adapter (`:2121-2127`), packer, loader (`slqw4_native_runtime.py:2940`); interleaved RoPE adjacent-pair rotation with pos=0 identity for both modes (`eka1_adapter.py:3004-3013`, tested `test_eka1_adapter.py:716-724`); direct `ent.dtype`/router-bias checks + `upstream_dtype` serialization/validation (`eka1_adapter.py:2381-2391, 2680-2687`, `nc_24`); no gcd=64 exemption in `compute_exact_budget` (`v5_hf_packer.py:1178-1184`); `verify_all_consumed` checks `prefetched_raw` in both resolvers (`eka1_adapter.py:2059-2067`, `v5_hf_packer.py:2317-2327`); `v5_neg >= 95` floor at `test_sili_vertical.py:3567`.

## 2. P0 FINDINGS
None.

## 3. P1 FINDINGS
None.

## 4. P2 FINDINGS
None.

## 5. FRESH ADVERSARIAL CHECKS & PUBLIC HYGIENE
- Underflow heuristic (`any(ch in "123456789" for ch in tok.split("e")[0])`) correctly distinguishes `1e-999` (rejected) from `"0"`/`"-0.0"`/`"0e5"` (allowed); applied identically in all three strict loaders.
- `type(...) is int/bool` used throughout (not `isinstance`), so JSON `true`/`1` cannot cross bool/int boundaries.
- C11 `sv_slqw_open` bounds checks are overflow-guarded (`u64_range_valid` before `payload_offset + payload_bytes != file_size`), TOCTOU re-fstat present, pad bytes verified zero.
- `run_live_pack` refuses repo-tree writes, requires pinned 40-char SHA, `HF_JOB_ID` + `--confirm-paid-run` for live spend; single- vs multi-shard paths share the same resolver/verifier.
- Tests use `require(...)` not bare asserts; negative controls assert exact error codes; RoPE test asserts `False` vs `True` outputs actually differ (`rope_mode_diff > 1e-2`), guarding against a dead branch.
- Hygiene spot-check: `README.md` links all relative; `LICENSE` is Apache-2.0 (201 L); `Makefile` fails closed on missing nvcc/cuobjdump; no host paths, secrets, or internal IDs observed in any file read (full-tree grep scan not re-run here, but every manifest file section was read directly).
```

# Blinded External Auditor Critiques (R1) — `Moissanite-Labs/sili-vertical` (`feat/eka1-a3-mla @ 98e3db8c`)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `SOP-14` / `SOP-24` / `profiles/council-router.md` / `H4` Strict Zero-Claude Pareto Tier-P1 Panel (`0` Claude models, `0` Gemini external auditors, `$0.00` CPU/local verification)
- **Blinded Prompt Verification:** `BLINDNESS_GREP_CLEAN` + `aletheia audit-check PASS` (`0` model/vendor/tier/CLI/prior-verdict tokens in `PROMPT_BLIND.md`, `sha256:0db9e99009352d8deeb4b71dbe495fafcdc17b1799c83707bc515e9448d40e4a`)
- **Target Snapshot:** Read-only (`chmod -R a-w`) isolated `git archive` export of `feat/eka1-a3-mla @ 98e3db8c1d856e369c3d09d044de9f54bf8c86fa` (`26` tracked files) + `feat_eka1_a3_mla.diff` (`6,091` lines, `sha256:5443a927670bbf307fbc3a21012a00f4cbd6fa7531b942b93016529220e1516d`) + `SILI_EKA1_STAGE_RECEIPT.md` (`88` lines, `sha256:cf8987ebc584be205cd32b1a2c89021bd3960770d31a3ca35b8fd1686a370a33`) in `$HOME/.cache/aletheia-snaps/sili_eka1_r1_audit/snap/`, deleted post-verdict (`SNAP_GONE=1`).

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 600 --cwd <ro-snap>` (`hermes chat --query-file PROMPT_BLIND.md --oneshot -Q --max-turns 48 --run-budget 600 --in <ro-snap> -m deepseek/deepseek-v4.1-flash-1017`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=1` (post-output exit after emitting full critique & `session_id`; read-only snapshot untouched), `elapsed=326.5s`, `log=12,487 B` (`sha256:cf0a6aa6dddae65890f0ab8d3b9ae762151dfb7f0edf5b05eb35d7b9c8426e95`), `homing=UNCERTAIN p_fail=0.32 score=+0.36`
- **Raw Verdict:** **`HOLD_FOR_PUBLIC_PUSH`** (`P0: 0 | P1: 4 | P2: 7`)
- **Host Cross-Check Disposition:** **`HOLD_FOR_FIX`** (`0 | 4 | 7` net across panel) — **`P1-1`** (`Slqw5ArchiveLoader` skips `mla_ext` contract when key absent), **`P1-2` part 1** (`n_global_attn_layers > 0` omitted from C11/Python MLA header guards), **`P1-3`** (`v5_hf_packer.run_live_pack` EKA-1 archive rejected by `eka1_adapter.read_and_verify_slqw5`), and **`P1-4`** (standalone `v5_hf_packer.load_json_strict_bytes` lacks duplicate-key/finite-float/CRLF/int-digit checks) all **LIVE-REPRODUCED on host** (`PROBE1`..`PROBE4`); `P1-2` part 2 (`n_global + n_ssm <= num_layers` + `test_sili_vertical.py:1679` `arch=None` for Goedel `64 > 40`) moved to `P2-1`; `P2-1..P2-4, P2-6, P2-7` reproduced and accepted (`P2-2..P2-7`); **`P2-5`** ("EKA-1 almost certainly sharded") **REFUTED on host** via pinned upstream `hf_model_api.json` (`siblings` confirms single unsharded `model.safetensors`, `52.62 GB`).

```text
VERDICT: HOLD_FOR_PUBLIC_PUSH

COUNTS: P0=0 | P1=4 | P2=7

1. VERIFIED CHECKS

ABI / container (static read only)
- `csrc/sili_vertical.h:42-51`: `SV_FAMILY_EKA1_MLA_LATENT_MOE=10U`, `SV_FAMILY_MAX=10U`, `SV_ATTN_MASK_MLA=(1U<<5)`, `SV_ATTN_MASK_VALID=0x3FU`.
- Constant parity across `codecs_ref.py:51-59`, `v5_hf_packer.py:138-146` (package import) and `v5_hf_packer.py:126-146` (standalone fallback), `eka1_adapter.py:121-122`, `slqw4_native_runtime.py:2827-2839`.
- Fail-closed MLA header rule `(attn_mask & 0x25)==0x25 && global_head_dim>0` present in C (`csrc/slqw_mmap.c:228-234`), `codecs_ref.py:844-848`, packer standalone parser (`v5_hf_packer.py:476-479`), adapter manifest validator (`eka1_adapter.py:2587-2625`).
- v4 compatibility preserved: v4 reserved bytes `164..255` must be zero (`slqw_mmap.c:205,237-241`; `codecs_ref.py:687`); v5 zeroes only `196..255`.
- ctypes ABI extended in lockstep with C (`native_bridge.py:32-81`), including all eight routing fields.
- C negative controls are real: family 10 accept plus family 11, `0x40` mask, `0x21` mask, `global_head_dim=0` rejection (`test_sili_vertical.c:566-622`).

Arithmetic (all recomputed by hand from code constants)
- `6*1*320 = 1,920`; NVFP4 `1920*9/16 = 1,080 B/tok`; BF16 `1920*2 = 3,840 B/tok`.
- `7,199,476,608 + 49,930,240 + 347,078,656 + 70,778,880 = 7,667,264,384`.
- `+469,762,048 = 8,137,026,432`; `7.7 GiB = 8,267,812,044.8` (Lean floors to `8,267,812,044`); slack `130,785,612 B = 124.727 MiB`.
- `7,848,143,744 + 469,762,048 = 8,317,905,792`; over 7.7 GiB by `50,093,748 B = 47.773 MiB`; under 8 GiB by `272,028,800`.
- Host RAM `709,632,000 + 536,870,912 = 1,246,502,912 < 26 GiB`.
- Params: `26,300,483,392 = 25,272,149,184 + 1,028,334,208`; `9,504 + 406 = 9,910`; `params_fp32_raw = 7,913,472 + 1,017,024 = 8,930,496` matches `v5_hf_packer.py:985`.
- Lean witnesses are consistent: `nat_lt_of_add_eq` requires `a + 1 + d = b` (`CausalEndocrineGate.lean:916`), so every `d` is difference-minus-one; all five offsets check out (`CausalEndocrineGate.lean:962-966`).
- Costs: core `5,997/200 = 29.985 <= 2,999/100`; full10 `3,961/100 = 39.61`; full11 `2,173/50 = 43.46`; EKA-1 stage-1 `77/20 = 3.85` (`tests/test_sili_vertical.py:1892-1909`).
- FP32 protection delta `31,117,197` and MXFP8-router total `7,643,771,264` recompute exactly (`tests/test_eka1_adapter.py:302,315`).

Lean
- 18 `#print axioms` directives (`VerifyAxioms.lean:4-21`) and 18 matching theorem declarations; no `sorry`, `axiom`, `Mathlib`, `simp`, `omega`, `native_decide`, `partial`, `unsafe` occurrences.
- Theorem 18 has 13 conjuncts, 13 `refine` entries, 5 arithmetic witnesses (`CausalEndocrineGate.lean:947-966`); statement is non-vacuous arithmetic, not `True`.
- `lakefile.toml`/`lake-manifest.json` show zero packages; toolchain pinned `v4.36.0`.

Hygiene / claims
- 26 tracked files match README; no `/home/`, `/Users/`, secrets, `Track *`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, or `#6xxx` in tracked files.
- No bare `assert` in `src/`, `csrc/`, or `tests/`; README relative links resolve; 26 `__global__` kernels match the "26 kernels" prose.
- Test suite has 22 named negative controls and no bare asserts; INT64_RAW is rejected before float SQNR (`eka1_adapter.py:2262-2267`), matching nc_18.

2. P0 BLOCKING FINDINGS

None found by static review. The container readers are bounds-checked (mmap size/offset/CRC, `u64_range_valid`, post-`fstat` TOCTOU recheck) and no path allows OOB access on the paths read.

3. P1 BLOCKING FINDINGS

P1-1. `Slqw5ArchiveLoader` treats `mla_ext` as optional for EKA-1.
- `src/sili_vertical/slqw4_native_runtime.py:2830` gates the entire stride/mask contract on `if is_mla and "mla_ext" in self.manifest`.
- A `family_id == 10` archive with no `mla_ext` therefore loads; `routing_descriptor()` (`:2880-2882`) simply omits it. The adapter's own verifier correctly requires it (`eka1_adapter.py:2599-2600`).
- Failure mechanism: a hand-crafted/truncated manifest yields a "valid" EKA-1 loader with no `kv_lora_rank`/`qk_rope_head_dim`/`global_head_dim` provenance; downstream code either KeyErrors or allocates KV from header fields alone, silently bypassing the `kv_rank + rope_d == global_head_dim` check.
- Fix: for `is_mla`, require `mla_ext` present and an object; do not make validation conditional on key presence.

P1-2. MLA/SSM layer-count invariants are enforced only by the adapter reader, not by the C container, `parse_slqw_header_py`, or `Slqw5ArchiveLoader`.
- `csrc/slqw_mmap.c:228-234` and `codecs_ref.py:844-847` check `0x25` and `global_head_dim>0`, but not `n_global_attn_layers > 0` nor `n_global + n_ssm <= num_layers`. Only `read_and_verify_slqw5` checks the sum (`eka1_adapter.py:2742-2746`).
- Concrete evidence: `tests/test_sili_vertical.py:1679-1691` writes all 11 families with `arch=None`, so `write_slqw5_archive_py` substitutes `QWEN4_ARCH.num_layers = 40`. Goedel then has `n_global=16, n_ssm=48` (`64 > 40`) and both the C reader and Python parser accept it; the test asserts success.
- Same gap allows family 10 with `attn_mask=0x25`, `global_head_dim=320`, but `n_global_attn_layers=0` (zero KV), which is internally contradictory.
- Failure mechanism: routing metadata that cannot describe the declared layer count reaches a runtime that sizes per-layer attention/SSM state from these fields, producing zero-length or out-of-range state instead of a fail-closed error.
- Fix: add both checks to C, `codecs_ref.parse_slqw_header_py`, and `Slqw5ArchiveLoader`; require MLA archives to have `n_global > 0`.

P1-3. Packer-emitted EKA-1 `mla_ext` is rejected by the adapter's own verifier.
- `v5_hf_packer.py:4340-4354` emits `kv_lora_rank`, `qk_rope_head_dim`, `global_kv_heads`, `global_head_dim`, `global_k_eq_v`, `rotary_interleaved` — but not `compressed_kv_elems_per_tok_per_layer`.
- `eka1_adapter.py:2603-2607` requires that field for every MLA archive, so `read_and_verify_slqw5()` on a production-packed EKA-1 archive raises `SLQW_BAD_MLA_CONTRACT` ("must be exact int, got NoneType").
- Not exercised: packer output is only loaded via `Slqw5ArchiveLoader` (`tests/test_sili_vertical.py:2296`), and only adapter-written archives go through the adapter verifier (`tests/test_eka1_adapter.py:548-570`). This contradicts the "standalone-mode parity" claim.
- Fix: emit `compressed_kv_elems_per_tok_per_layer: mla_g_hd` (and ideally `layer_indices`) in the packer branch; add a cross-test that feeds `run_live_pack` output to `read_and_verify_slqw5`.

P1-4. Standalone (`except ImportError`) JSON loading is not fail-closed, and this is the production HF Jobs execution path.
- `v5_hf_packer.py:194-200`: fallback `load_json_strict_bytes` uses plain `json.loads(..., parse_constant=...)`; it does not reject duplicate keys, `1e999 -> inf` via `parse_float`, integer-token overflow, or float underflow.
- Package mode is strict (`codecs_ref.py:190-207`: duplicate-key hook, finite parse_float, underflow rejection, bounded ints). The PEP 723 script run as `hf jobs uv run ... v5_hf_packer.py` cannot relative-import `codecs_ref`, so it always takes the lax fallback.
- Failure mechanism: duplicate `weight_map` keys silently last-win (shard ambiguity), and non-finite/overflow floats in `config.json`/index.json survive parsing where package-mode tests would reject them. The receipt's "standalone-mode parity" assertion is therefore false.
- Fix: mirror the strict hooks in the fallback (or inline a shared strict loader), and add a standalone-mode negative-control test.

4. P2 NON-BLOCKING FINDINGS

P2-1. `rope_theta` is coerced with `float(...)`, not `require_finite_float`.
- `v5_hf_packer.py:4351`: `float(cfg_obj.get("rope_theta", 10000.0))` accepts `True -> 1.0` and unbounded ints; `Inf` only fails later at `canonical_json_bytes(allow_nan=False)`. Related: `extract_config_arch_fields` (`:1489-1502`) uses bare `int()` on config values, so `true`, numeric strings, and negative values are silently accepted or crash in `struct.pack`.
- Impact is manifest metadata for the pinned model (which presumably has `10000.0`), but it violates the fail-closed config claim. Suggest exact type + finite + `>0` checks.

P2-2. MXFP8 G32 quantizer is duplicated, not delegated.
- `eka1_adapter.py:2095-2137` and `v5_hf_packer.py:3117-3152` are two hand-maintained copies (currently bit-identical). Receipt P2-1 claims "zero duplicated codec math" but only names NVFP4/D4/E8. Move to `codecs_ref.py` and import in both to prevent drift.

P2-3. Interleaved MLA RoPE uses a non-standard output ordering, and the "independent" test shares it.
- `eka1_adapter.py:2963-2968` de-interleaves, rotates halves, and returns evens-then-odds instead of re-interleaving. The test reference at `tests/test_eka1_adapter.py:401-410` implements the same ordering, so the `1e-12` check cannot detect a layout mismatch vs Megatron's `apply_rotary_pos_emb`.
- No effect on the pinned model (`rotary_interleaved=False`, asserted at `tests/test_eka1_adapter.py:139`), and attention logits are permutation-invariant because q and k share the permutation. But the "BOTH modes verified" claim overstates independence.

P2-4. Receipt P2-8 overclaims dtype enforcement in `write_slqw5_eka1`.
- `eka1_adapter.py:2354-2543` validates SHA, name uniqueness, and packed length, but not `ent.dtype`; `tensors_meta` (`:2416-2426`) omits dtype entirely, so `read_and_verify_slqw5` cannot enforce upstream dtypes. The only dtype check is in `classify_tensor` (`:1359-1365`), exercised by nc_21 (`tests/test_eka1_adapter.py:1418-1421`).
- Not exploitable through the archive format (dtype is not serialized), but the receipt is inaccurate.

P2-5. Dry-run manifest hardcodes EKA-1 as unsharded.
- `eka1_adapter.py:3366-3367`: `weight_files=["model.safetensors"], sharded=False`. A 26.3B BF16 checkpoint is ~52.6 GB, above the practical single-file limit, so the pinned repo is almost certainly indexed/sharded. The mock test uses one file (`tests/test_sili_vertical.py:2284`), so this is unverified against upstream. Fix: derive from `model.safetensors.index.json` or mark as unknown.

P2-6. D4_4D4STAR alignment exemption is wrong but dormant.
- `v5_hf_packer.py:1085` permits `D4_4D4STAR_H64` (128-element groups) when `linear_gcd % 64 == 0`. No current 64-gcd spec selects that codec, so no live budget error; remove the exemption.

P2-7. Companion-resolver leak on prefetch and minor JSON underflow parity gap.
- `CrossShardScaleResolver.verify_all_consumed` (`eka1_adapter.py:2019-2033`) checks deferred and same-shard aux but not leftover `prefetched_raw` entries; prefetched-but-never-consumed companions go unreported.
- `eka1_adapter.load_json_strict_bytes` (`:290-305`) does not reject float underflow to `0.0`, unlike `codecs_ref.py:185-186`. Low impact because `rope`/`eps` require `>0`, but it is a parity divergence.

5. VERIFICATION LIMITS

- No execution was performed: `make test-cpu`, `make lib`, `make sass-audit`, `lake build`, `lake env lean VerifyAxioms.lean`, `leanchecker --fresh`, the Python suites, `--plan-hf-jobs`, `--dry-run-all`, and the C11 roundtrip were not run. All claims about ASan/UBSan cleanliness, register counts, `LDL=0/STL=0`, build success, and deterministic SHA-256 outputs are untestable statically.
- The `18/18` literal `[]` axiom claim depends on running `#print axioms`; static reading confirms 18 directives and no forbidden constructs, not the printed output.
- Upstream parity (`9,910` keys/dtypes/shapes, `9,504` backbone + `406` MTP) requires `--upstream-meta-dir`, which is absent from this snapshot. I verified internal consistency of the canonical map and its arithmetic, not equality to `soketlabs/EKA-1` metadata.
- Upstream config details (`mtp_num_layers`, `mamba_rms_norm_eps`, `rope_scaling.type`, sharding layout, exact tensor names) could not be checked; P2-5 is therefore a plausibility finding, not a confirmed fact.
- The receipt's bit-exact package-vs-standalone SHA equality and its five-run determinism claims cannot be reproduced without executing the suites.
- The C11/CUDA A3 kernel is universal GQA (`sv_nvfp4_gqa_v5_decode_*`); the "A3_MLA_320Elem_YaRN_AbsorbedKV" required adapter is implemented only as Python reference math, not as a dedicated MLA kernel. README line 14 discloses deferred non-Qwen4 v5 decoding, so this is a scope caveat rather than a hidden claim, but the adapter name overstates kernel coverage.

session_id: local-ae4e1063088c57d0fa8cb747a9333b2530387b90534bcb860d44ccb38266d524
```

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360 --cwd <ro-snap>` (`vibe --workdir <ro-snap> --trust --auto-approve --output json --max-turns 48 --time-limit 360 --thinking low --enabled-tools read_file --prompt-file PROMPT_BLIND.md --model mistral-large-4-0`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=163.2s`, `12` reasoning turns, `46` RO `file_system.read_file` effects (`0` writes, `0` shells), `log=632,313 B` (`sha256:59d0f22d9c67788ac85d0f600f66207957d259cb654cb9a077f9941073e5678d`), `extracted=4,661 B` (`sha256:08f281a16866de9676fcec5eec40b6d99b3b8fcbb4e159cf8e5c81cbd91b748c`), `homing=ORBITING p_fail=0.16 score=+0.67`
- **Raw Verdict:** **`CLEAR_FOR_PUBLIC_PUSH`** (`P0: 0 | P1: 0 | P2: 3`)
- **Host Cross-Check Disposition:** Confirmed all arithmetic, Lean Theorem 18 non-vacuity, and public hygiene checks; all `3` findings reproduced on host and consolidated into blocking `P1-2` (`Slqw5ArchiveLoader` optional `mla_ext`), blocking `P1-3` (standalone `load_json_strict_bytes`), and `P2-2` (`rope_theta` `float(...)` coercion).

```text
All manifest slices read. Audit complete — here is the report.

---

# Adversarial Pre-Push Audit Report — `feat/eka1-a3-mla @ 98e3db8c`

**VERDICT: CLEAR_FOR_PUBLIC_PUSH**
**COUNTS: P0=0 | P1=0 | P2=3**

## 1. VERIFIED CHECKS

**ABI parity (checklist §1a):** `SV_FAMILY_EKA1_MLA_LATENT_MOE = 10U` / `SV_FAMILY_MAX = 10U` and `SV_ATTN_MASK_MLA = (1U<<5)` / `SV_ATTN_MASK_VALID = 0x3FU` are identical in `csrc/sili_vertical.h:44-53`, `csrc/slqw_mmap.c:205-235`, `codecs_ref.py:40-59` (`FAMILY_IDS[...]=10`, `ATTN_MASK_VALID=0x3F`), `v5_hf_packer.py` BOTH package-import mode (line ~53) AND standalone `except ImportError` fallback (lines ~125-135), `slqw4_native_runtime.py:2830-2860`, and `eka1_adapter.py:131-145`.

**Fail-closed MLA enforcement:** `(attn_mask & 0x25) == 0x25 && global_head_dim > 0` enforced in C11 (`slqw_mmap.c:228-235`), `codecs_ref.py` parse (`~843-849`) and both writers (`~905-910`, `~1000-1006`), standalone packer parse/write (`~472-477`, `~525-530`), `eka1_adapter.read_and_verify_slqw5`/`_validate_slqw5_manifest` (requires `mla_ext` with `kv_lora_rank+qk_rope_head_dim == global_head_dim == header g_hd`, `global_kv_heads==1`, `global_k_eq_v is True`, exact-bool `rotary_interleaved`), and `Slqw5ArchiveLoader` (C11 header gate + `mla_ext` stride check, `slqw4_native_runtime.py:2828-2850`). Negative controls for `family_id=11`, `0x40`, `0x21`, `g_hd=0` present in `test_sili_vertical.c:560-620` and both Python suites (nc_09/nc_11, v5 header negs in `test_sili_vertical.py:1690-1720`).

**Arithmetic (§2):** all re-derived by hand: `6*1*320=1920`; `1920*9/16=1080` B/tok; `1920*2=3840` B/tok; `7,199,476,608+49,930,240+347,078,656+1080*65536 = 7,667,264,384` B; `+469,762,048 = 8,137,026,432 < 8,267,812,044` (= floor(7.7 GiB) of 8,267,812,044.8) ✓; BF16: `7,848,143,744+469,762,048 = 8,317,905,792`, and `8,267,812,044 < 8,317,905,792 < 8,589,934,592` (8.0 GiB) ✓; host RAM `1,246,502,912` ✓; `9,504+406=9,910` ✓; `2173/50 = $43.46` (test asserts `total_cents==4346`), `CORE8F=2999/100` (core total `5997/200`, cents 2999), `FULL10=3961/100` ✓; `params_fp32_raw = 8,930,496` recomputed analytically (raw norms `1,017,024` + router `23*128*2688 = 7,913,472`) matches both `eka1_adapter.py` and the `silieka1_26b_v2` spec ✓.

**Lean (§3):** full 968-line read of `CausalEndocrineGate.lean` — no `sorry`/`axiom`/`native_decide`/`omega`/`decide`/Mathlib; `nat_lt_of_add_eq` is `a + 1 + d = b → a < b` (line ~918), so Theorem 18's witnesses (`37<63` via `25`, etc.) are exact and non-vacuous; `VerifyAxioms.lean` has 18 `#print axioms` lines including Theorem 18; `lake-manifest.json` `"packages": []`; toolchain `v4.36.0`.

**I/O safety (§2):** `O_DIRECTORY|O_NOFOLLOW` ancestor walks, `..` rejection, post-`fstat` size checks (TOCTOU), strict JSON (dup keys, NaN/Inf, CRLF), exact-`bool`/`exact-int` guards, INT64_RAW rejected in SQNR gate, span/overlap/nbytes validation, symlink negative controls (nc_14) — all present. No bare `assert`s, internal IDs, or `/home/` paths observed in any file read; README prose (11 specs / 10 family IDs / 9 lineages / 18/18 / 12 dry-run jobs) matches code.

## 2. P0 BLOCKING FINDINGS
None.

## 3. P1 BLOCKING FINDINGS
None.

## 4. P2 NON-BLOCKING FINDINGS
- `src/sili_vertical/slqw4_native_runtime.py:2828` — `Slqw5ArchiveLoader` checks the `mla_ext` manifest contract only `if is_mla and "mla_ext" in self.manifest`; a `family_id=10` archive lacking `mla_ext` passes the loader (C11 header gate still fires). `eka1_adapter._validate_slqw5_manifest` requires `mla_ext` unconditionally for MLA archives. Suggest requiring it here too for parity.
- `src/sili_vertical/v5_hf_packer.py` standalone fallback `load_json_strict_bytes` (~line 200) lacks duplicate-key and CRLF rejection that package-mode `codecs_ref.load_json_strict_bytes` has — a package-vs-standalone strictness gap.
- `src/sili_vertical/v5_hf_packer.py:~4344` — `mla_ext["rope_theta"] = float(cfg_obj.get("rope_theta", 10000.0))` bypasses `require_finite_float`/exact-bool checks used in `eka1_adapter.from_hf_config`; a bool/NaN `rope_theta` in a hand-fed config would pass here.

## 5. VERIFICATION LIMITS
Static read-only audit per constraints: I did **not** execute `lake build`/`leanchecker`, `make test-cpu`/`sass-audit`, or any Python test suite, so the receipt's runtime claims (RC=0 builds, 18/18 `[]` axiom prints, bit-exact SHA-256 determinism, ASan/UBSan cleanliness, SASS register/spill counts) are unverified here and should be re-run before push. All arithmetic, ABI constants, fail-closed paths, and Lean witness structure were verified by direct reading and hand recomputation only.
```

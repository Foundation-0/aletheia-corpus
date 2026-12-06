# Blinded External Auditor Critiques (R3) — `Moissanite-Labs/sili-vertical` (`feat/eka1-a3-mla @ f21959a2`)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `SOP-14` / `SOP-24` / `profiles/council-router.md` / `H4` Strict Zero-Claude Pareto Tier-P1 Panel (`0` Claude models, `0` Gemini external auditors, `$0.00` CPU/local verification)
- **Blinded Prompt Verification:** `BLINDNESS_HITS: []` + `aletheia audit-check PROMPT_BLIND.md --safety-scan --include-host-hygiene PASS` (`0` model/vendor/tier/CLI/prior-verdict tokens in `PROMPT_BLIND.md`, `6,973 B` / `57 L`, `sha256:db1a82b9349e0d4bc367bf636348766705188498148d8fcb5e9166150bb81f72`) and `MANIFEST.md` (`sha256:0c37b06c833aed498d511ffa993917aabdd9cfc0c0afca89d448f484f054d07e`, `audit-check PASS`)
- **Target Snapshot:** Read-only (`chmod -R a-w`) isolated `git archive` export of `feat/eka1-a3-mla @ f21959a2385b426ea9b0494322a3df548f5eb599` (`26` tracked files) + `diff_r2_to_r3.patch` (`1,031 L`, `sha256:67706d5791f21c92172fab48dce90315e2c05563b41ade27f3f9b390502810c6`) + `diff_main_to_r3.patch` (`7,963 L`, `sha256:7424d4f0b8055f058c2cfb79193c088c74b33cbdc375f03fd200d30f6d028633`) + `SILI_EKA1_R3_CLOSURE_RECEIPT.md` (`57 L`, `sha256:ddc48af5fde55fe9fbeb7b9a1e89f884667bfb64d98ad068c0a00fb15c66198b`) in `$HOME/.cache/aletheia-snaps/sili_eka1_r3_audit/`, deleted post-verdict (`SNAP_GONE=1`).

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 600 --cwd <ro-snap>` (`route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=240.8s`, `log=12,940 B` / `79 L` (`sha256:ef20e2fea56bfe3cfeb2d39d7bb074c9ec2ccfe79092acd01c045fdf7be42cf8`), `homing=ORBITING p_fail=0.29 score=+0.41 (0.3ms)`
- **Raw Verdict:** **`CLEAR_FOR_PUBLIC_PUSH`** (`P0=0 | P1=0 | P2=7`)
- **Host Cross-Check Disposition:** **`CLEAR_FOR_PUBLIC_PUSH` (`P0: 0 | P1: 0 | P2: 6`)** — Confirmed `P1-1` and `P2-1..5` + `FP32_RAW` finiteness closure (`0` blockers); **reproduced** `hermes` `P2-1..P2-5` and `P2-7` (`P2-6` in consolidated report) on host; **refuted** `hermes` `P2-6` (`v5_hf_packer.py:1978-1983` `pack_tensor_vectorized_torch` already checks `torch.isfinite(t32).all()`, live-verified `WEIGHT_NONFINITE` for `NaN`/`Inf`).

```text
VERDICT: CLEAR_FOR_PUBLIC_PUSH
COUNTS: P0=0 | P1=0 | P2=7

Scope Note: This was a read-only static review. No shell command, build, Lean check, C11/ASan run, or test execution was performed. Findings are based only on the exact `read_file` slices cited below, selected from `MANIFEST.md`; there was no exhaustive whole-repo grep.

1. Closure Verification Matrix

P1-1 — write_slqw5_eka1 router roles/dtypes/provenance/nc_24: PASS
  - Router recognition now uses production classifier roles plus legacy suffixes: eka1_adapter.py:2386-2423 matches `LATENT_MOE_ROUTER_BIAS`/`router_bias` and `.mlp.router.e_score_correction_bias`, and `LATENT_MOE_ROUTER_WEIGHT`/`router_weight` and `.mlp.router.weight`.
  - Bias enforces `FP32_RAW` -> `ERR_ROUTER_UNDERQUANTIZED` and `F32`/`FP32` -> `ERR_ROUTER_BIAS_DTYPE` (eka1_adapter.py:2394-2405). Weight enforces `ROUTER_PROTECTED_CODECS` -> `ERR_ROUTER_UNDERQUANTIZED` and `BF16`/`F32`/`FP32` -> `ERR_ROUTER_WEIGHT_DTYPE` (eka1_adapter.py:2406-2417). Non-router uses `ALLOWED_WEIGHT_DTYPES = {BF16,F16,F32,FP32}` (eka1_adapter.py:113, 2418-2423), so `I8` fails `ERR_WEIGHT_DTYPE`.
  - Absent routers now produce `"NOT_OBSERVED"` (eka1_adapter.py:2491-2492; defaults at 1010-1019), and `router_promotion` becomes `"NOT_OBSERVED"` (1016-1017), so no fabricated `BF16`/`F32`.
  - `nc_24` is non-vacuous: it derives entries via `adapter.classify_tensor(...)` then mutates them, covering `ERR_WEIGHT_DTYPE`, `ERR_ROUTER_BIAS_DTYPE`, `ERR_ROUTER_WEIGHT_DTYPE`, `ERR_ROUTER_UNDERQUANTIZED`, plus positive F32/BF16/NOT_OBSERVED provenance (test_eka1_adapter.py:1572-1650). Suite 3's F32 assertion is also non-vacuous: the synthetic checkpoint actually contains `mlp.router.weight` F32 and `e_score_correction_bias` F32 (test_eka1_adapter.py:491-492, 574-581).
  - `read_and_verify_slqw5` does not inspect router dtype strings, so `"NOT_OBSERVED"` is clean (eka1_adapter.py:2587-2747).

P2-1 — 4-D MXFP4 `*_blocks` expert `upstream_dtype`: PASS
  - `run_live_pack` resolves `t_name`, then for `.expert_` slices checks `base_t_name`, then `f"{base_t_name}_blocks"`, then `f"{t_name}_blocks"` (v5_hf_packer.py:4561-4568). A 4-D `...gate_up_proj_blocks` U8 tensor emits `...gate_up_proj.expert_{e}` in both torch and stdlib paths (v5_hf_packer.py:2771-2799, 3054-3083), and `observed_dtypes` is populated from the original shard keys (v5_hf_packer.py:2596-2599), so `..._blocks` resolves to `U8`.
  - Test asserts every packed tensor has a non-empty `upstream_dtype` and that `...gate_up_proj.expert_0` is `U8` (test_sili_vertical.py:2266-2273).

P2-2 — `codecs_ref` histogram / extra_manifest integrity: PASS (with P2 caveat below)
  - Canonical maps and `_derive_codec_histogram` validate `codec`/`codec_id` parity and reject unknown/mismatched codecs (codecs_ref.py:41-55, 893-923). `_merge_extra_manifest_v5` rejects forged `codec_histogram` and header-bound keys (codecs_ref.py:926-951).
  - Both writers always emit the derived histogram and exact-int `sku_id` (codecs_ref.py:991-994, 1012, 1015; 1110-1113, 1131, 1134). Reader recomputes `actual_hist` from the tensor table and requires equality (eka1_adapter.py:2685-2747).
  - Negative controls cover mismatched histogram (`SLQW5_BAD_MANIFEST`), mismatched codec/codec_id (`SLQW5_BAD_TENSOR`), and `sku_id=True` (`SLQW_BAD_SKU`) (test_sili_vertical.py:2545-2597). Caveat: the writer codec allowlist is broader than the reader's rate table; see P2-1 finding.

P2-3 — `Slqw5ArchiveLoader` v5_ext / layer-index parity: PASS (with P2 caveat below)
  - Exact keyset and exact-int equality of `manifest["v5_ext"]` vs header (slqw4_native_runtime.py:2829-2841); `architecture.num_layers` parity when present (2842-2849); overflow-safe `n_global + n_ssm <= num_layers` (2850-2857).
  - `_check_layer_indices` enforces exact int, `[0,num_layers)`, strictly increasing unique (2859-2877); `mla_ext` count == `n_global` (2920-2931); `latent_moe_ext` non-empty, `n_routed_experts`/`num_experts_per_tok`/`moe_latent_size` parity (2932-2968); `mamba2_ext` count == `n_ssm` and `ssm_kind == mamba2` when non-empty (2969-2994); pairwise disjointness (2995-3008); EKA-1 three-way partition `len(mla)+len(moe)+len(m2)==num_layers` (3009-3014).
  - Non-EKA-1 compatibility: the extra checks are gated on `is_eka1` or key presence (2920, 2932, 2940, 2969, 2977), so a non-EKA-1 `0x25` archive without `layer_indices` skips count checks, and `n_ssm == 0` is allowed. The implemented EKA-1 invariant is the correct 3-way partition (6+23+23=52), not `n_global+n_ssm==num_layers`.
  - Tests cover tampered v5_ext, overlapping mamba2/mla indices, missing latent_moe_ext, and wrong-length mamba2 indices (test_sili_vertical.py:2599-2639).

P2-4 — `_validate_rope_scaling_cfg`: PARTIAL
  - Rejection of unknown types (`bogus_rope`), unknown keys, empty dicts, bool-as-number, NaN/Inf, negative/zero bounds, and `beta_fast <= beta_slow` is implemented (v5_hf_packer.py:1651-1721). Positive YaRN parity and 6 negative controls exist (test_sili_vertical.py:2641-2677).
  - Parity with `eka1_adapter.Eka1ArchConfig.from_hf_config` is incomplete: packer allows 7 scaling types incl. non-yarn and `rope_type`-only, accepts float `factor`/`beta_*`, and requires only `factor` for yarn (v5_hf_packer.py:1640-1721, 4636), while the adapter requires `type=="yarn"` and exact-int `factor`/`original_max_position_embeddings`/`beta_fast`/`beta_slow` plus positive `mscale`/`mscale_all_dim` (eka1_adapter.py:709-720, 749-758). See P2-3 finding.

P2-5 + FP32_RAW finiteness: PASS (with P2 caveat below)
  - Standalone mirrors package canonical maps, `QWEN4_ARCH`, `_derive_codec_histogram_sa`, exact-int `sku_id`, `arch=None`, payload sha/length bounds, and guarded `extra_manifest` (v5_hf_packer.py:628-707). Package equivalents at codecs_ref.py:1101-1135.
  - `_quantize_tensor_bytes(..., "FP32_RAW")` rejects non-finite and bool values with `WEIGHT_NONFINITE` (v5_hf_packer.py:3428-3436). Standalone and package probes cover NaN/Inf and `arch=None` (test_sili_vertical.py:2459-2543, 2675-2677). Caveat: caller-supplied crc/sha trust; see P2-4 finding.

Cross-cutting C11/Python/Lean + standalone JSON + hygiene: PASS (reviewed scope)
  - Overflow-safe layer sum in C11: `(uint64_t)n_global + (uint64_t)n_ssm > (uint64_t)num_layers` (csrc/slqw_mmap.c:228), with MLA `n_global > 0` and `global_head_dim > 0` (csrc/slqw_mmap.c:232-240). Python equivalents use arbitrary-precision ints (codecs_ref.py:861-870; v5_hf_packer.py:598-607; eka1_adapter.py:2796-2813). Lean Theorem 18 encodes the concrete `0<6`, `0<320`, `6+23+23=52`, `6+23<52` witnesses (lean/CausalEndocrineGate.lean:947-971).
  - Standalone strict JSON mirrors `_reject_dup_keys`, `_parse_int_bounded`, `_parse_float_finite`, and `\r` rejection (v5_hf_packer.py:238-273); the subprocess probe covers all six error codes (test_sili_vertical.py:2467-2480).
  - Hygiene: Apache-2.0 LICENSE present (LICENSE:1-3); README/Makefile contain no host paths or credentials (README.md:1-151, Makefile:1-65). No bare `assert`, `eval`/`exec` of data, `pickle`, or `torch.load` was observed in the reviewed slices; the standalone probe uses `importlib`/`exec_module` on trusted local source (test_sili_vertical.py:2460-2465). This was a spot-check, not an exhaustive whole-tree grep.

2. P0 Findings
None.

3. P1 Findings
None.

4. P2 Findings

P2-1 Reference writers accept codecs/tensor schemas the reader rejects.
  Mechanism: `_derive_codec_histogram` accepts any `cname in CODEC_NAME_TO_ID`, which includes `D4_4D4_H64` (id 2) and `E8_PLE_OFFLINE` (id 7), and accepts entries with only `codec_id` (codecs_ref.py:41-52, 893-923). The reader requires `cname in CODEC_RATES` and the full tensor key set (eka1_adapter.py:154-162, 2680-2722), and that rate table omits ids 2 and 7. Neither writer validates the full schema before emitting (codecs_ref.py:954-1064, 1067-1200; v5_hf_packer.py:647-765).
  Impact: `write_slqw5_archive_py` / `write_slqw5_from_payload_file_py` can return success for an archive `read_and_verify_slqw5` rejects (`SLQW_BAD_TENSOR_TABLE`). Not reachable through the production packer (`_select_codec_for_tensor` never emits ids 2/7, v5_hf_packer.py:3369-3406), and the reader still fails closed.

P2-2 Two verifiers have different acceptance sets.
  Mechanism: `Slqw5ArchiveLoader.__init__` checks `v5_ext`, `architecture.num_layers`-if-present, and EKA-1 layer indices, but not top-level `schema`/`family_id`/`sku_id`/`codec_histogram` or the other architecture fields (slqw4_native_runtime.py:2820-2857). `_validate_slqw5_manifest` checks those (eka1_adapter.py:2596-2626, 2743-2747) but does not validate `latent_moe_ext`/`mamba2_ext` layer indices, counts, disjointness, or partition at all (eka1_adapter.py:2587-2747; loader does at slqw4_native_runtime.py:2932-3014).
  Impact: an archive tampered only in a header-bound manifest field can pass the C11 loader and fail the Python verifier, or vice versa. No memory-safety exploit was identified in the reviewed paths, but the "fail-closed loader" and the Python audit are not equivalent.

P2-3 rope_scaling parity gap between packer and adapter.
  Mechanism: packer allowlists non-yarn types and `rope_type`-only, accepts float `factor`/`beta_*`, and requires only `factor` for yarn (v5_hf_packer.py:1640-1721, 4636); adapter requires `type=="yarn"`, exact-int `factor`/`original_max_position_embeddings`/`beta_fast`/`beta_slow`, and positive `mscale`/`mscale_all_dim` (eka1_adapter.py:709-720, 749-758). Packer writes `mscale`/`mscale_all_dim` as numbers (v5_hf_packer.py:4663-4679), while `build_v5_manifest_extensions` writes Fraction strings (eka1_adapter.py:1040-1050). The reader never validates `mla_ext.rope_scaling` (eka1_adapter.py:2645-2671).
  Impact: an EKA-1 config the packer accepts can be one the adapter/oracle rejects, and the two producers emit different `rope_scaling` schemas. The current negative controls cover only malformed cases and the positive test covers a complete integer YaRN dict.

P2-4 `write_slqw5_from_payload_file_py` trusts caller-provided payload crc/sha.
  Mechanism: both package and standalone writers pack `payload_crc32` and `payload_sha256_bytes` into the header without recomputing them from the payload file, checking only `copied == payload_bytes` (codecs_ref.py:1101-1102, 1141-1155, 1183; v5_hf_packer.py:664-665, 713-725, 751). `write_slqw5_archive_py` computes crc/sha itself by contrast (codecs_ref.py:1022-1024).
  Impact: mismatched caller metadata yields a writer "success" whose archive only fails later verification. This is fail-closed at read time, but the write-side integrity guarantee is weaker than the sibling writer's.

P2-5 Package writer architecture validation/coercion gap.
  Mechanism: `write_slqw5_archive_py` indexes `a["num_layers"]` directly, raising `KeyError` instead of `SLQW5_BAD_HEADER` for a missing key (codecs_ref.py:984-985), and `int(a.get(...))` silently coerces bool/float for the other header fields while the manifest retains the original non-int value (codecs_ref.py:1028-1032). The reader requires exact ints for those fields (eka1_adapter.py:2623-2626). The standalone writer added a presence check but still coerces (v5_hf_packer.py:666-668, 718-722).
  Impact: a public reference writer can emit an archive its own reader rejects, and one failure mode surfaces as `KeyError` rather than a structured `SiliVerticalError`.

P2-6 FP32_RAW finiteness guard does not cover the torch quantizer.
  Mechanism: the new guard lives only in `_quantize_tensor_bytes` (v5_hf_packer.py:3428-3436), used on the `py_f32` branch (v5_hf_packer.py:4554). The torch branch calls `pack_tensor_vectorized_torch` (v5_hf_packer.py:4546-4549), which relies on `_iter_safetensors_streaming` to reject non-finite F32/F16/BF16/FP8 inputs (v5_hf_packer.py:2932-2942).
  Impact: defense-in-depth gap; a future caller that hands non-finite values to the torch packer for `FP32_RAW` would not get the `WEIGHT_NONFINITE` guard. Current production inputs are pre-screened.

P2-7 Router-weight codec is not required to match `adapter.router_codec`.
  Mechanism: `write_slqw5_eka1` accepts any codec in `ROUTER_PROTECTED_CODECS` for router weights (eka1_adapter.py:2406-2417), but the manifest's `router_weight_codec` and `router_weight_promotion` come from `self.router_codec` (eka1_adapter.py:1066-1068), while the tensor table records the entry's actual `ent.codec` (eka1_adapter.py:2453-2456). A manually constructed router entry with `MXFP8_G32` while `adapter.router_codec == "FP32_RAW"` passes and would be labeled as if it were an FP32 promotion.
  Impact: router provenance can disagree with the actual stored codec. Both codecs are in the protected set, so the precision floor holds, but the promotion label can be false. `nc_24` covers underquantized D4 and bad dtype, not a protected-codec mismatch.

session_id: local-a5753e36a8d2bfff94a2da1dceeb97988c4e778e73ed694c2ebec6b45328fae8
```

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360 --cwd <ro-snap>` (`--enabled-tools read_file`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=121.7s`, `8` reasoning turns, `28` effects (`file_system.read_file`, `0` writes/shells), `raw_log=344,136 B` (`sha256:18d356b0d4902a556b2f7be19bf2a192b960bb3e952d14896d2a7accd755cefd`), `extracted=4,779 B` / `24 L` (`sha256:8529ce7e7db20dd02f64675e95d4ad9a56b55077443429159a3ebc919b86945b`), `homing=ORBITING p_fail=0.17 score=+0.66 (0.3ms)`
- **Raw Verdict:** **`CLEAR_FOR_PUBLIC_PUSH`** (`P0=0 | P1=0 | P2=0`)
- **Host Cross-Check Disposition:** **`CLEAR_FOR_PUBLIC_PUSH` (`P0: 0 | P1: 0 | P2: 0`)** — Accurately verified `P1-1`, `P2-1..5`, `FP32_RAW` finiteness, Lean/C11 cross-checks, and `LICENSE`/`README.md`/`Makefile` hygiene from source slices; Panel A + host probes caught 7 non-blocking `P2` edge/asymmetry notes.

```markdown
All targeted slices verified directly against source. Final report:

VERDICT: CLEAR_FOR_PUBLIC_PUSH
COUNTS: P0=0 | P1=0 | P2=0

**Scope Note:** Read-only static review of the `repo_ro/` snapshot (`feat/eka1-a3-mla @ f21959a2`) using `read_file` only — no shell, builds, Lean execution, tests, subagents, or writes were run. Test-suite pass claims in the receipt were not re-executed; closure verification below is source-level.

**1. Closure Verification Matrix**

| Item | Result | Evidence |
|---|---|---|
| P1-1 router roles/dtypes/provenance | PASS | `repo_ro/src/sili_vertical/eka1_adapter.py:2386-2424` — `write_slqw5_eka1` matches `LATENT_MOE_ROUTER_BIAS`/`router_bias` + `.mlp.router.e_score_correction_bias` suffix (enforces `FP32_RAW` → `ERR_ROUTER_UNDERQUANTIZED`, `F32`/`FP32` → `ERR_ROUTER_BIAS_DTYPE`) and `LATENT_MOE_ROUTER_WEIGHT`/`router_weight` + `.mlp.router.weight` suffix (`ROUTER_PROTECTED_CODECS`, `BF16`/`F32`/`FP32` → `ERR_ROUTER_WEIGHT_DTYPE`); absent routers yield `"NOT_OBSERVED"` at `eka1_adapter.py:2491-2492` and `build_v5_manifest_extensions` maps it to `router_promotion="NOT_OBSERVED"` (`eka1_adapter.py:1011-1016`); `nc_24` is non-vacuous, classifier-derived with 4 error codes + F32/BF16/NOT_OBSERVED positive provenance (`tests/test_eka1_adapter.py:1569-1650`), plus Suite 3 provenance asserts (`tests/test_eka1_adapter.py:571-578`) |
| P2-1 4-D MXFP4 `*_blocks` `upstream_dtype` | PASS | `repo_ro/src/sili_vertical/v5_hf_packer.py:4561-4567` — `.expert_` slices resolve `observed_dtypes` base, then `{base}_blocks`, then `{t}_blocks`; test asserts all tensors have non-empty `upstream_dtype` and the `expert_0` slice is `"U8"` (`tests/test_sili_vertical.py:2266-2272`) |
| P2-2 codec_histogram / extra_manifest integrity | PASS | `codecs_ref.py:41-58` (`CODEC_ID_TO_NAME`, `_V5_PROTECTED_MANIFEST_KEYS`), `:893-955` (`_derive_codec_histogram`, `_merge_extra_manifest_v5`), emitted in both writers (`codecs_ref.py:1010,1130`); `read_and_verify_slqw5`/`_validate_slqw5_manifest` recompute and compare histogram fail-closed (`eka1_adapter.py:2739-2745`); negative controls for histogram/codec/sku_id tamper in `tests/test_sili_vertical.py` (diff lines 809-1031, verified present) |
| P2-3 `Slqw5ArchiveLoader` v5_ext/layer-index parity | PASS | `repo_ro/src/sili_vertical/slqw4_native_runtime.py:2827-2840` exact keyset + `require_exact_int` + equality vs header (`SLQW_V5_EXT_MISMATCH`), `architecture.num_layers` parity (`:2841-2850`), strictly-increasing unique range-checked indices (`:2860-2877`), count parity vs `n_global_attn_layers`/`n_ssm_layers`, disjointness (`:2977-2990`), full EKA-1 partition (`:2991-2998`), `n_routed_experts`/`num_experts_per_tok`/`ssm_kind` parity — consistent with `eka1_adapter._validate_slqw5_manifest` (`eka1_adapter.py:2584-2680`); non-EKA-1 archives keep the `<= num_layers` guard without forced partition, no contradiction |
| P2-4 `_validate_rope_scaling_cfg` | PASS | `v5_hf_packer.py:1638-1722` — allowlisted types/keys, `type`/`rope_type` consistency, `factor >= 1.0`, u32 `original_max_position_embeddings >= 1`, `beta_fast > beta_slow > 0`, positive mscale/factors, `extrapolation_factor >= 0`, exact-bool `truncate`; `require_finite_float` rejects bool/NaN/Inf (`v5_hf_packer.py:1669-1676`); wired into `run_live_pack` (`v5_hf_packer.py:4636`); `Eka1ArchConfig.from_hf_config` YaRN path uses exact-int/positive-fraction checks (`eka1_adapter.py:710-760`) |
| P2-5 + FP32_RAW standalone parity | PASS | Standalone fallback mirrors package mode: `CODEC_ID_TO_NAME`/`QWEN4_ARCH`/strict JSON (`v5_hf_packer.py:136-240`), `_derive_codec_histogram_sa` + protected-key merge + exact-int `sku_id` + `arch=None → QWEN4_ARCH` + 32-B SHA / 32-GiB bounds (`v5_hf_packer.py:625-712`); `WEIGHT_NONFINITE` guard on `FP32_RAW` in `_quantize_tensor_bytes` (`v5_hf_packer.py:3427-3434`); standalone `-I -B` subprocess probe covers `sku_id=99/True`, `arch=None`, NaN/Inf (`tests/test_sili_vertical.py`, diff lines 809-1031) |
| Cross-cutting C11/Lean/hygiene | PASS | `csrc/slqw_mmap.c:216-217` overflow-safe `(uint64_t)` layer sum; `:225-233` MLA 0x25 + `n_global_attn_layers > 0` + `global_head_dim > 0`; Lean Thm 18 `6+23+23=52`, `0 < 6`, `0 < 320` (`lean/CausalEndocrineGate.lean:949-957`); `VerifyAxioms.lean` prints 18 theorems; strict JSON rejects `\r`, dup keys, >4096-digit ints, non-finite/underflow floats (`codecs_ref.py:176-213`); README/Makefile clean, no leaks/draft markers observed in read slices; tests use `require(...)` not bare `assert` in audited regions |

**2. P0 Findings:** None.

**3. P1 Findings:** None.

**4. P2 Findings:** None. (Informational only: `repo_ro/LICENSE` was not line-audited; it is the standard 201-line Apache-2.0 text referenced by README/headers.)
```

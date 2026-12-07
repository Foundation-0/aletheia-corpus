# Blinded Multi-Arch Tier-P1 Audit (`SOP-11` / `H4`): Isolated `EKA-1` `A3-MLA + LatentMoE` Adapter (R1)

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-eka1-r1` (`#6681`) per `SOP-11` / `profiles/council-router.md` / `H4` Strict Zero-Claude Pareto Tier-P1 Panel (`0` Claude models, `0` Gemini external auditors, `$0.00` CPU-only local verification, read-only snapshot `$HOME/.cache/aletheia-snaps/eka1_r1_audit/` deleted + `rmdir`'d post-verdict `SNAP_GONE=1`).
- **Target Under Audit (`$HOME/Projects/expedition/scratch/eka1_adapter/`, untouched read-only):**
  - `eka1_mla_latent_moe_adapter.py` (`2,652` lines, `sha256:7e0f19439b94e22d63c599eb79fd3dd272865600a7b12828096339d40fd41f85`)
  - `test_eka1_adapter.py` (`694` lines, `sha256:5f0c855401c44b2bc6e291bd6e2a2aaf614ff96e01829545e102382d07bcdfff`)
  - `DRY_RUN_EKA1_MANIFEST.json` (`181` lines, `sha256:1f829217ebb27feb04256c9f0994eb4a65ca328ceb9d7f573e334af27a8cd11e`)
  - `EKA1_ADAPTER_RECEIPT.md` (`98` lines, `sha256:049f41d6008f7880b20f68cb9202cb1954f287bea4553b687c9eff9c9f8ab84a`)
  - `upstream_meta/{config.json,hf_model_api.json,model_safetensors_header.json,tokenizer_config.json}` (`f7bba523`, `20890554`, `58971b22`, `f6f6b08d`)
- **Overall R1 Audit Verdict:** **`BLOCK_INTEGRATION`** (**`P0: 1 | P1: 6 | P2: 7`**)
- **Headline Assessment:** All `9,910 / 9,910` `soketlabs/EKA-1` tensor counts, `26,300,483,392` total / `25,272,149,184` backbone / `1,028,334,208` stripped MTP parameter totals, `gcd = 64` alignment, absorbed `320`-elem MLA KV cache math, split Mamba-2 state/conv math (`49,930,240 B`), exact `fractions.Fraction` 64K VRAM budgets (`7,667,264,384 B = 7.140696 GiB` NVFP4 KV; `7,848,143,744 B = 7.309153 GiB` BF16 KV), `$3.8500` (`77/20`) HF Jobs dry-run pricing, and `5/5` bit-exact `test_eka1_adapter.py` runs (`b50f964d...`) are arithmetically exact. **However, Track 2B integration is BLOCKED by `1` `P0` interface/stride mismatch and `6` `P1` defects** (`v5_ext.global_head_dim=192` + `attn_mask=33` vs Track 2B/receipt `320` + `global_k_eq_v=True` -> `37`, dead `rotary_interleaved=False` flag in `apply_megatron_mla_rope`, unvalidated manifest tensor table in `read_and_verify_slqw5`, unpatched C ABI `SV_FAMILY_MAX=9U`/`0x1F` rejection, false `moe_router_dtype=fp32` provenance in receipt, unbounded per-tensor safetensors allocation, and codec-set-only Stage-2 SQNR gate).

---

## 1. External Cross-Family Pareto Tier-P1 Auditor Panel (`H4` Zero-Claude Enforced)

| Reviewer CLI | Model (Tier-P1) | Isolation & Flags | Runtime / Effects | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `hermes` | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480` (`--oneshot -Q --max-turns 48 --run-budget 480 --in <ro-snap>`, `route=PASS h4=PASS`, clean prompt `bde84063`) | `237.5s`, `rc=0`, `log=15,841 B`, `homing=ORBITING p_fail=0.24` | **`BLOCK_INTEGRATION`** (`1\|6\|15`) | **Caught `P0-1` (`global_head_dim=192` vs `320`), `P1-1` (dead `rotary_interleaved=False`), `P1-2` (`SV_FAMILY_MAX=9U`), `P1-3` (`read_and_verify_slqw5` unvalidated manifest), `P1-4` (false `moe_router_dtype=fp32`), `P1-5` (unbounded safetensors tensor span), `P1-6` (codec-set-only SQNR gate)** and `13` valid `P2` items (`P2-12` E8 z-solve & `P2-1` `+2,688` active-param arithmetic claim **refuted** by host). |
| `vibe` | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`, `route=PASS h4=PASS`, clean prompt `bde84063`) | `92.9s`, `rc=0`, `5` turns, `13` RO `read_file` effects (`0` write/shell), `log=247,707 B`, `homing=ORBITING p_fail=0.17` | **`PASS`** (`0\|1\|3`, pre-integration gate on `P1`) | **Independently caught `F1` (`global_head_dim=192` vs `320`, blocking live integration)**, `F2` (`read_and_verify_slqw5` unvalidated manifest), `F3` (`O_NOFOLLOW`/traversal + `32 GiB` payload buffering), and `F4` (`family_id=10` / `0x21` vs `sili_vertical.h`). |
| Council Cross-Check | Host deterministic & live checks | SHA-256 + `5x` `-I` parity (`3x -I -B`, `-I -O -B`, `-I -B -W error`) + `aletheia audit-check` + independent `model_safetensors_header.json` / `config.json` / `codecs_ref.py` parity + live `P1-2`/`P1-6`/`P2-2` repros + Track 2B `converged_v2_{registry,packer}.py` diff | `$0.00` CPU-only (`0` weights downloaded) | **`BLOCK_INTEGRATION`** (`1\|6\|7`) | **Confirmed `P0-1` (plus `attn_mask=33` vs `37` `K_EQ_V` divergence), `6/6` `P1`s, and `7` consolidated `P2`s; refuted `hermes` `P2-12` (`E8` exactness `0.0` err on `256` lattice pts) & `P2-1` `+2,688` (`final_norm` makes `3,585,623,232` exact).** |

Full verbatim external critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_EKA1_R1_CRITIQUES.md` (`sha256:92c82bb105e62497370f717fe267c87d10e26ca7fe3dfe14d2cdf0bb12d47f54`, `audit-check PASS`, `SNAP_GONE=1`).

---

## 2. Independent Host Deterministic Verification Matrix (`$0` CPU / Offline)

| Domain | Check | Result / Digest |
| :--- | :--- | :--- |
| **SHA-256 Integrity** | All `8` files in `scratch/eka1_adapter/` | **PASS**: `7e0f1943` (`.py`), `5f0c8554` (`test`), `1f829217` (manifest), `049f41d6` (receipt), `f7bba523` (`config.json`), `20890554` (`hf_model_api.json`), `58971b22` (`model_safetensors_header.json`), `f6f6b08d` (`tokenizer_config.json`) |
| **`5x` Deterministic Suite** | `python3 -I -B` (3x), `-I -O -B`, `-I -B -W error` on `test_eka1_adapter.py` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) | **Bit-exact `5/5 PASS`**: `rc=0`, identical stdout (`9,831 B`, `sha256:b50f964d44627b82790b4ce546e3ee072bedd6d78253c935753a04313531b358`), `0` bare `assert`s, `0` skips, `PYCACHE=0` |
| **Hygiene & Safety Scan** | `PYTHONPATH=.../aletheia-s168-velocity-engine python3 -B -m aletheia audit-check scratch/eka1_adapter --safety-scan` | **`PASS`**: `8/8` files scanned (`2` `.py`, `5` `.json`), `crlf=0`, `pycache=0`, `leak=0`, `bare_assert=0`, `safety_findings=0`, `symlink=0` |
| **Independent Header Audit** | Direct parse of `model_safetensors_header.json` + `config.json` + `hf_model_api.json` (bypassing adapter) | **EXACT MATCH**: `9,910` tensors (`9,504` backbone + `406` `mtp.layers.0.*`), `26,300,483,392` params (`9,886` `BF16` = `26,300,480,320`; `24` `F32` = `3,072` `e_score_correction_bias`), `0` span overlaps/gaps (`52,600,972,928 B`), `gcd=64` (`0` non-64), `"moe_router_dtype" in cfg == False` |
| **Codec Wire Parity** | Adapter codecs vs `repos/sili-vertical` (`feat/track2b-v5-adapters:src/sili_vertical/codecs_ref.py`) | **`E8_H64` & `NVFP4` bit-exact** (`0.0` diff); **`D4_SHIFT256_H64` cross-unpack `0.0` diff** (encoder scale search uses `(0.65,0.85,1.05)` vs `codecs_ref` `(0.55,0.75,1.00)`); **`E8` z-solve `0.0` err** across `240` minimal + `16` norm-4 $E_8$ pts |
| **Live Bug Repros** | Host CPU probes against `eka1_mla_latent_moe_adapter.py` | **REPRODUCED**: `P0-1` (`v5_ext` `192`/`33` vs `320`/`37`), `P1-2` (OOB/aliased manifest accepted), `P1-6` (`4` rows passed `9,504`-tensor histogram), `P2-2` (`"false"` parsed as `True`) |

---

## 3. Blocking Findings (`P0 = 1`, `P1 = 6` — Fix Before Track 2B Integration)

### `P0-1` — `.slqw v5` Emits `global_head_dim = 192` & `attn_mask = 33` vs. Track 2B / Receipt Contract `320` & `37` (`0x25`)
- **Location:** `eka1_mla_latent_moe_adapter.py:695,709,2094`, `DRY_RUN_EKA1_MANIFEST.json:172,175`, vs. `EKA1_ADAPTER_RECEIPT.md:92` & `scratch/track2b_v2/converged_v2_registry.py:285-288`, `converged_v2_packer.py:603-620`
- **Detected By:** Panel A (`hermes` `P0-1`), Panel B (`vibe` `F1`), & Host Cross-Check (`attn_mask` `K_EQ_V` mismatch).
- **Root Cause & Impact:** `build_v5_routing_fields()` emits `"global_head_dim": self.cfg.q_head_dim` (`128 + 64 = 192`) and `"attn_mask": ATTN_MASK_GLOBAL | ATTN_MASK_MLA` (`33 = 0x21`, omitting `ATTN_MASK_K_EQ_V = 4`). Yet `EKA1_ADAPTER_RECEIPT.md:92` specifies `ModelFamilySpec(..., n_global_attn_layers=6, global_kv_heads=1, global_head_dim=320, global_k_eq_v=True)`, which under Track 2B's `compute_exact_budget()` sizes absorbed KV as `n_global_attn_layers * global_kv_heads * global_head_dim * 1 = 6 * 1 * 320 = 1,920` elems/tok and under `build_v5_routing_fields()` sets `ATTN_MASK_K_EQ_V` (`37 = 0x25`). Emitting `192` into the `.slqw v5` binary header causes any Track 2B registry/C runtime reading `v5_ext.global_head_dim` to allocate `6 * 1 * 192 = 1,152` elems/tok (**40% under-allocation**) and mis-stride the `320`-elem `[c_kv (256), k_pe (64)]` buffer (silent attention corruption). Furthermore, `v5_ext` carries no `global_kv_heads` (`=1`) field in the 8-`uint32` slot.
- **Required Fix:** Emit `"global_head_dim": self.cfg.mla_kv_latent_elems` (`320`), align `attn_mask` (`0x21` vs `0x25` with explicit `ATTN_MASK_K_EQ_V` semantics in Track 2B `build_v5_routing_fields`), include `global_kv_heads: 1` explicitly in `manifest["mla_ext"]`, regenerate `DRY_RUN_EKA1_MANIFEST.json`, and assert `v5_ext["global_head_dim"] == 320` and `6 * 1 * v5_ext["global_head_dim"] == budget["mla_kv_elems_per_tok"]` in `test_eka1_adapter.py`.

### `P1-1` — `apply_megatron_mla_rope()` Ignores `cfg.rotary_interleaved` (`config.json:123` is `false`)
- **Location:** `eka1_mla_latent_moe_adapter.py:374,590,725,2262-2270`, `upstream_meta/config.json:123` (`"rotary_interleaved": false`)
- **Detected By:** Panel A (`hermes` `P1-1`), confirmed by host `rg`.
- **Root Cause & Impact:** `from_hf_config()` parses `rotary_interleaved` into `Eka1ArchConfig`, which is never read anywhere afterwards. `build_v5_manifest_extensions()` hardcodes `"megatron_even_odd_to_halves_rope": True` (`:725`), and `apply_megatron_mla_rope()` unconditionally permutes `[e0, o0, e1, o1, ...] -> [e0, e1, ..., o0, o1, ...]`. Because `test_eka1_adapter.py` uses the same function in both absorbed and unabsorbed paths, any RoPE pairing mismatch against upstream `soketlabs/EKA-1` (`modeling_eka.py`) is invisible locally.
- **Required Fix:** Pass `rotary_interleaved=cfg.rotary_interleaved` through `mla_forward_reference()` / `apply_megatron_mla_rope()` and `mla_ext`, and verify RoPE pairing against `soketlabs/EKA-1`'s `modeling_eka.py` before C11/CUDA kernel implementation.

### `P1-2` — `read_and_verify_slqw5()` Skips Manifest Tensor-Table & `v5_ext` Parity Validation (Live-Reproduced)
- **Location:** `eka1_mla_latent_moe_adapter.py:2111-2175`
- **Detected By:** Panel A (`hermes` `P1-3`), Panel B (`vibe` `F2`), live-reproduced by host.
- **Root Cause & Impact:** After verifying header fields, CRCs, payload SHA-256, and IRIS `fmix32`, `read_and_verify_slqw5()` strict-parses `manifest` JSON without validating `manifest["tensors"]` or `manifest["v5_ext"]`. A live-reproduced archive with valid CRC/SHA/IRIS declaring `offset=99999999`, `nbytes=4`, `shape=[256000, 2688]`, and `manifest["v5_ext"]["global_head_dim"] = 999999` (vs. header `192`) passed `read_and_verify_slqw5()` cleanly — exposing downstream native loaders to OOB reads or tensor aliasing.
- **Required Fix:** Validate `manifest["schema"] == "sili_vertical_universal.v5"`, `manifest["v5_ext"] == header v5_ext`, `len(tensors) == num_tensors`, unique names, `64`-byte-aligned non-overlapping `[offset, offset + nbytes)` within `payload_bytes`, and exact `nbytes == _ceil_mul_frac(prod(shape), CODEC_RATES[codec][0])`.

### `P1-3` — `family_id = 10` and `attn_mask = 0x21` Exceed Current Track 2B / `sili_vertical.h` Bounds
- **Location:** `eka1_mla_latent_moe_adapter.py:65,73-74,2122-2124` vs. `repos/sili-vertical` (`feat/track2b-v5-adapters:csrc/sili_vertical.h:47,55`) & `scratch/track2b_v2/converged_v2_packer.py:325,912-913`
- **Detected By:** Panel A (`hermes` `P1-2`) & Panel B (`vibe` `F4`).
- **Root Cause & Impact:** Shipped Track 2B readers enforce `SV_FAMILY_MAX = 9U` and `SV_ATTN_MASK_VALID = 0x1FU`, rejecting any EKA-1 `.slqw v5` archive (`SLQW_BAD_HEADER`) until Hunk 1 of `EKA1_ADAPTER_RECEIPT.md:88-90` lands atomically in `sili-vertical` and `scratch/track2b_v2/`.
- **Required Fix:** Land `FAMILY_IDS["eka1_mla_latent_moe"] = 10` (`SV_FAMILY_MAX = 10U`) and `ATTN_MASK_MLA = 1 << 5` (`0x3F`) across C and Python headers/validators in the Track 2B integration PR.

### `P1-4` — False Upstream Config Provenance Claim in `EKA1_ADAPTER_RECEIPT.md:23`
- **Location:** `EKA1_ADAPTER_RECEIPT.md:23` vs. `upstream_meta/config.json:1-127` & `upstream_meta/model_safetensors_header.json`
- **Detected By:** Panel A (`hermes` `P1-4`), verified by host script.
- **Root Cause & Impact:** The receipt states router protection matches `"upstream moe_router_dtype=fp32"`, but `"moe_router_dtype"` does not exist in `config.json`, and all `23` `mlp.router.weight` `[128, 2688]` matrices in `model_safetensors_header.json` are `BF16` (`F32` params are strictly the `24` `e_score_correction_bias` `[128]` tensors = `3,072` params).
- **Required Fix:** Amend `EKA1_ADAPTER_RECEIPT.md:23` to state that `mlp.router.weight` (`BF16`) is protected via lossless `FP32_RAW` upcast alongside native `F32` `e_score_correction_bias`.

### `P1-5` — `read_safetensors_subset_raw()` Lacks Per-Tensor Byte Cap vs. Declared `shape`/`dtype`
- **Location:** `eka1_mla_latent_moe_adapter.py:1463-1493`
- **Detected By:** Panel A (`hermes` `P1-5`), confirmed by host inspection.
- **Root Cause & Impact:** `read_safetensors_subset_raw()` checks `0 <= s0 <= s1 and base + s1 <= file_size` (`<= 64 GiB`) without checking `s1 - s0 == dtype_bytes(dtype) * prod(sh)` or capping per-tensor allocation. A crafted header can force a multi-GB `bytearray` OOM read on remote companion-scale fetches.
- **Required Fix:** Enforce `s1 - s0 == dtype_bytes(m["dtype"]) * prod(sh)` and a bounded per-tensor cap (e.g., `<= 4 GiB` or caller-expected byte size).

### `P1-6` — `evaluate_stage2_sqnr_gate()` Checks Codec-Set Membership Only, Not Tensor Completeness (Live-Reproduced)
- **Location:** `eka1_mla_latent_moe_adapter.py:1951-1998` vs. `scratch/track2b_v2/converged_v2_packer.py:2902-2909`
- **Detected By:** Panel A (`hermes` `P1-6`), live-reproduced by host.
- **Root Cause & Impact:** The gate requires only `required_codecs <= codecs_covered`, omitting `tensors_verified_count == len(per_tensor)` and total/per-codec tensor count checks. Host repro passed a `4`-row `per_tensor` payload against a `9,504`-tensor `codec_histogram` (`status='PASS'`).
- **Required Fix:** Enforce `tensors_verified_count == len(per_tensor)`, `len(per_tensor) == expected_count` (or explicit sampled policy parity with Track 2B), and duplicate-name rejection.

---

## 4. Non-Blocking Hardening Notes (`P2 = 7`) & Refuted External Claims

1. **`P2-1` — Symlink/Traversal, PID Temp Collision, & Whole-Archive RAM Buffering** (`eka1_mla_latent_moe_adapter.py:292-305,325-343,1512-1585,2098,2141,2170`): `_safe_open_regular_fd` checks `O_NOFOLLOW` on the leaf only (no `O_DIRECTORY | O_NOFOLLOW` ancestor walk); `CrossShardScaleResolver` passes unvalidated `weight_map` shard filenames (`../`, absolute paths) to `shard_fetcher`; `safe_atomic_write_bytes` uses `.tmp.<pid>` without uniqueness/cleanup or parent dir `fsync`; `write_slqw5_eka1` (`:2098`) and `read_and_verify_slqw5` (`:2141,2170`) materialize the whole payload (`MAX_SLQW_ARCHIVE_BYTES = 32 GiB`) in RAM instead of streaming chunks as in `converged_v2_packer.py:765,945`.
2. **`P2-2` — Weak Bool/Config Validation, Hardcoded Constants, & Strict CR Rejection** (`eka1_mla_latent_moe_adapter.py:254,589-590,617,622,625,764`): `bool(cfg[...])` accepts strings like `"false"` -> `True` (live-reproduced); `mamba_d_conv=4` and `mamba2_ext.norm_eps="1e-5"` are hardcoded rather than sourced/validated from config; `load_json_strict_bytes` (`:254`) rejects any `\r` byte (`JSON_CRLF`), which would fail on CRLF upstream HF configs.
3. **`P2-3` — `CrossShardScaleResolver` Same-Shard & F8 Arithmetic Scope** (`eka1_mla_latent_moe_adapter.py:1521-1600`): Only cross-shard scale keys (`sf_base != sf_k`) are queued into `deferred_cross_shard_aux` and enforced by `verify_all_consumed()`; same-shard unused scales are unchecked, any `_RX_WEIGHT_SCALE_COMPANION` match outside the fixed suffix list aborts packing, and `fetch_companions` returns raw bytes without `F8_E4M3` `_scale_inv` block-dequantization arithmetic (not needed for `BF16`/`F32` `EKA-1`, but required if reused on FP8 checkpoints).
4. **`P2-4` — `write_slqw5_eka1()` Missing Payload Size & Duplicate-Name Guards** (`eka1_mla_latent_moe_adapter.py:2016-2035`): Does not assert `len(raw) == ent.packed_bytes` or reject duplicate tensor names in `tensors_payload`.
5. **`P2-5` — 64K-Context VRAM Overhead Realism & Host RAM Key Naming** (`eka1_mla_latent_moe_adapter.py:1310,1323,1394`, `DRY_RUN_EKA1_MANIFEST.json:19,63`): Exact byte sums are verified (`7,667,264,384 B` NVFP4 / `7,848,143,744 B` BF16; `49,930,240 B` Mamba-2 state+conv1d = `23 * (64*64*128 + 6144*3) * 4`; `347,078,656 B` = `320 + 11 MiB`; `+31,117,197 B` P471 delta), **but** `320 MiB` `CUDA_SCRATCH_DEFAULT_BYTES` is the sole runtime overhead term (no separate CUDA driver/cuBLAS/cuDNN context reserve or prefill activation tensor term). With `BF16` KV leaving only `+400.227 MiB` vs `7.700 GiB` usable (`+707.427 MiB` vs `8.000 GiB`), **NVFP4 KV (`+572.727 MiB` / `+879.927 MiB`) is strongly required for realistic 64K fit on 8 GiB RTX 3080**. Also `fits_31gb_host_ram` compares against `26 GiB` `HOST_USABLE_RAM_BYTES` (matching Track 2B `converged_v2_registry.py:338`, despite the `31gb` key name).
6. **`P2-6` — HF Jobs Dry-Run `$HOME/...` Argv Portability** (`eka1_mla_latent_moe_adapter.py:2580`, `DRY_RUN_EKA1_MANIFEST.json:130`): `"$HOME/Projects/expedition/scratch/track2b_v2/converged_v2_packer.py"` in `stage1_cmd` is flagged `"command_argv_mode": "portable_home_template"` for dry-run only; `hf jobs uv run` will not shell-expand `$HOME` nor find a local workstation path inside a remote HF Jobs container without mounting/uploading a Hub or repo script path before live launch.
7. **`P2-7` — Diagnostic & Test-Coverage Hardening** (`eka1_mla_latent_moe_adapter.py:560-562,2502-2538`, `EKA1_ADAPTER_RECEIPT.md:14`, `test_eka1_adapter.py:112,144-160,380-383`): (a) `marlin_128_unaligned_dims` inspects only `(1344, 1856)`, omitting `320` (`mla_kv_latent_elems`) and `64` (`mamba_num_heads`) which are also `% 128 != 0`; (b) `EKA1_ADAPTER_RECEIPT.md:14` should explicitly document that `3,585,623,232` active backbone params excludes `word_embeddings` (`688,128,000`) and includes `output_layer` + `final_norm` (`2,688`); (c) `test_eka1_adapter.py` lacks golden-vector parity tests against `codecs_ref.py`, an independent non-absorbed per-head score reference beyond linearity, a numerical Mamba-2 SSM forward check in `mamba2_concat_split_weights`, and full analytical category recomputation independent of the saved header.

**Refuted External Claims (Host Mathematical Cross-Check):**
- **`hermes` `P2-12` (E8 z-solve exactness) — REFUTED:** `c = e0 = (1,0,...,0)` is not an $E_8$ lattice vector (integer points in $E_8$ require even coordinate sum). Direct exhaustive evaluation across all `240` minimal vectors + `16` norm-4 axial vectors of $E_8$ confirmed `max_coset_err = 0.0`, and `pack_e8_h64_block`/`unpack_e8_h64_block` match `sili_vertical.codecs_ref` bit-for-bit (`0.0` diff).
- **`hermes` `P2-1` (`+2,688` active param discrepancy) — REFUTED:** Direct summation of `model_safetensors_header.json` confirms `non_routed (3,241,043,136) - word_embeddings (688,128,000) + active_routed (1,032,708,096) = 3,585,623,232` exactly (Panel A omitted `final_norm` `2,688` in manual check; only documentation of embedding exclusion is missing).

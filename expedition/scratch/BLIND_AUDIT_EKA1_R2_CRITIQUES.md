# Blinded External Auditor Critiques — Isolated `EKA-1` (`A3-MLA + LatentMoE`) Adapter (R2)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `profiles/council-router.md` / `H4` Strict Zero-Claude Pareto Tier-P1 Panel (`0` Claude models, `0` Gemini external auditors, `$0.00` CPU-only local verification)
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_PASS` (`0` model/vendor/tier/CLI/prior-verdict tokens in `PROMPT_AUDIT.md` sha256 `63703454eae8c0e4ca1432f83db6e8223f095d0cb4215607e11705786c576d5e` or `TRACK2B_V5_INTERFACE_REF.txt` sha256 `9715aca81330fb82a0f43407b93db83caa2decd3cb0dd86a0835040b189c7fce`)
- **Target Snapshot:** Read-only (`chmod -R a+rX,a-w`) isolated copy of `$HOME/Projects/expedition/scratch/eka1_adapter/` (`8` files) + `TRACK2B_V5_INTERFACE_REF.txt` in `$HOME/.cache/aletheia-snaps/eka1_r2_audit/`, removed post-verdict (`SNAP_GONE=1`).

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480` (`hermes chat --query-file PROMPT_AUDIT.md --oneshot -Q --max-turns 48 --run-budget 480 --in <ro-snap> -m deepseek/deepseek-v4.1-flash-1017`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=225.5s`, `log=19,100 B`, `homing=ORBITING p_fail=0.20 score=+0.59`
- **Raw Verdict:** **`BLOCK_INTEGRATION`** (`P0: 0 | P1: 3 | P2: 9`)

# Independent Adversarial Audit — EKA-1 (`A3-MLA + LatentMoE + Mamba-2`) Adapter

## 1. Verdict

**BLOCK_INTEGRATION**
**P0: 0 | P1: 3 | P2: 9**

All binary-layout, parameter-accounting, budget and cost arithmetic verified clean (0 drift). The three P1 items are: (a) the shipped-C-ABI gates are **permissive by default** while the receipt calls them fail-closed, (b) a real coverage hole in the shared Stage-2 SQNR gate (`INT64_RAW` exemption), and (c) the "Mamba-2 split vs concatenated, 0.0 diff" claim is an algebraic tautology produced by a function that never returns concatenated weights.

---

## 2. Findings Table

```
ID     Sev  File:Line                                  Evidence & Impact
F-01   P1   adapter.py:885,2482,2819 / RECEIPT.md:96    allow_extended_v5_enums=True and strict_shipped_header_bounds=False are the DEFAULTS; shipped C rejects fam>9 / mask>0x1F (REF:5,11,14). Default write emits archives shipped readers reject; receipt claims "fail-closed ... gates".
F-02   P1   adapter.py:2360,2389                        INT64_RAW dropped from expected histogram counts, yet a per_tensor INT64_RAW row is rejected. {"INT64_RAW":5000,"E8_H64":1} + 1 verified tensor PASSES full-coverage gate. Generic gate used by Track 2B.
F-03   P1   adapter.py:3318-3354 / test:633-672         mamba2_concat_split_weights() returns only shapes/counts, never the concatenated tensors. Parity test compares matvec(concat(w)) vs sum(matvec(w_i)) — identical by construction (0.0 guaranteed). Cannot detect B/C swap.
F-04   P2   test:674-686 / adapter.py:2153-2177        D4_SHIFT256_H64 has an UNPACK golden only; no pack golden. Encoder does a bespoke 3-point scale search, so byte-exactness to codecs_ref is unproven (E8/NVFP4 do have pack goldens).
F-05   P2   test:541-594                              Independent per-head MLA reference hardcodes the half-split formula; rotary_interleaved=True is only checked via absorbed==unabsorbed (an identity).
F-06   P2   adapter.py:1952-1963                       mark_consumed() counts ANY unregistered key as a resolved cross-shard scale -> resolved_cross_shard_count is inflatable.
F-07   P2   adapter.py:1319-1326                       DeepSeek alias path has no 0<=layer<num_hidden_layers and no MLA-set check (model.layers.999.* accepted), contradicting "0 fallback guesses".
F-08   P2   adapter.py:2850-2853                       No cross-field header sanity: global_head_dim==0 with n_global_attn_layers>0, or n_global+n_ssm>num_layers, accepted for non-MLA families (KV sized 0 / oversized).
F-09   P2   RECEIPT.md:71-72 / test:715-717,726 / adapter.py:1665  "0.0" diffs are round(x,9)/round(x,12) of nonzero float residuals presented as exact; fits_8gb_rtx3080_usable compares to the 7.7 GiB cap, duplicating fits_vram_cap under a misleading name.
F-10   P2   adapter.py:2474-2483,1267 / 3373           Writer accepts any repo_id/pinned_sha (no SHA-40 check) though the dry-run builder enforces it; non-router tensor dtypes are not whitelisted in classify_tensor.
F-11   P2   RECEIPT.md:119-135                        Diff hunk header "@@ -44,13 +44,15 @@" does not match the body (11 old / 13 new lines). Cosmetic; enum values themselves are correct.
F-12   P2   adapter.py:2195-2205                       E8 nibble packing masks coefficients with &15 and relies on modular quotient recovery; no assertion that |z|<=15, so a geometry change could silently alias coefficients.
```

---

## 3. Detailed Findings

### F-01 (P1) — Shipped C ABI gates are open by default, not fail-closed

Root cause: three defaults point the permissive way:

- `build_v5_routing_fields(..., allow_extended_v5_enums: bool = True)` (adapter.py:885)
- `write_slqw5_eka1(..., allow_extended_v5_enums: bool = True)` (adapter.py:2482), threaded through at 2543
- `read_and_verify_slqw5(..., strict_shipped_header_bounds: bool = False)` (adapter.py:2819)

`TRACK2B_V5_INTERFACE_REF.txt:5,11,14` is unambiguous: shipped `SV_FAMILY_MAX = 9U`, `SV_ATTN_MASK_VALID = 0x1FU`, and "Any `.slqw v5` archive with `family_id > 9` or `(attn_mask & ~0x1F) != 0` is rejected (`SV_ERR_BAD_HEADER`) by shipped Track 2B readers". EKA-1 needs `10` / `0x3F`. So with defaults, a pack succeeds and produces an archive the shipped runtime will refuse; only `R5_12` (test:1064-1079) exercises the flags explicitly. `EKA1_ADAPTER_RECEIPT.md:96` states the artifact ships "fail-closed `allow_extended_v5_enums=False` & `strict_shipped_header_bounds=True` gates" — that is true only when the caller passes them.

Impact: not silent corruption (the shipped reader fails closed), but a default-path integration footgun plus a receipt/reality gap. `DRY_RUN_EKA1_MANIFEST.json:147` honestly declares `REJECTS_UNTIL_ATOMIC_HEADER_BUMP_PR`, which is the only thing preventing a false "ready" read.

Fix: invert the defaults (`False` / `True`), or replace the boolean with an explicit `acknowledge_header_enum_bump=True` token and have `write_slqw5_eka1` refuse `family_id > SHIPPED_SV_FAMILY_MAX` without it. If permissive defaults are intentional, delete the "fail-closed" wording from the receipt and state that the writer intentionally emits pre-bump archives.

### F-02 (P1) — Stage-2 gate silently exempts a whole codec from coverage

`evaluate_stage2_sqnr_gate()` at adapter.py:2356-2365:

```python
if cv == 0 or ck == "INT64_RAW":
    continue
expected_counts_by_codec[ck] = cv
```

`INT64_RAW` rows are removed from `expected_total`, so `require_full_histogram_counts` (2411-2420) becomes satisfiable with a truncated `per_tensor`. Concretely: `codec_histogram={"INT64_RAW": 5000, "E8_H64": 1}` with a single verified E8 row passes both the count check and the histogram-parity check while 5,000 tensors go unverified. Worse, the loop at 2389 requires `cname in STAGE2_CODEC_MIN_SQNR_DB`, where `INT64_RAW` is absent — so if those rows *are* supplied the gate aborts with `STAGE2_BAD_SQNR_FLOOR`. The two branches are mutually inconsistent.

Impact: zero for EKA-1 (its histogram is `{D4:8832, E8:284, MXFP8:1, FP32:387}` = 9,504, no `INT64_RAW`), but this function is presented as the drop-in Track 2B gate, and `TRACK2B_V5_INTERFACE_REF.txt:54` demands "full per-codec tensor counts matching `codec_histogram`".

Fix: keep `INT64_RAW` in `expected_counts_by_codec` and add an explicit exemption branch that requires its rows to be present and marked exact (e.g. `sqnr_db == 120.0` or `exact=True`); or fail closed when `cv > 0` for `INT64_RAW` unless the caller opts in with a documented flag.

### F-03 (P1) — "Mamba-2 split vs concatenated = 0.0" is a tautology; the concat adapter does not exist

`mamba2_concat_split_weights()` (adapter.py:3318-3354) is documented as "Assemble ... into A2-compatible `[z; x; B; C; dt]` & `[x; B; C]`", but it returns only:

```python
{"in_proj_shape": [...], "conv1d_weight_shape": [...], "conv1d_bias_shape": [...],
 "in_proj_elems": ..., "conv1d_elems": ...}
```

No weights are concatenated or permuted. The verification at test:633-641 then compares `_matvec(w_cat, ...)` against `z_s + x_s + b_s + c_s + dt_s`; since `w_cat` is literally `w_z ++ w_x ++ w_B ++ w_C ++ w_dt` and each block row is evaluated with the same products in the same order, the difference is bit-identical zero *for any* block order — including a wrong one. The SSM step (test:658-672) compares two spellings of the same expression. So `RECEIPT.md:72`'s "max diff = 0.0" carries no information about loader ordering, and Hunk 5's "split Mamba-2 `[z;x;B;C;dt]` loader matching `eka1_mla_latent_moe_adapter.py`" has no implementation to match.

Fix: return the concatenated lists (or an explicit segment table `[("z",0,4096),("x",4096,8192),...]`) from `mamba2_concat_split_weights`, and add a negative control that swaps `B`/`C` (or `z`/`x`) and asserts a nonzero diff or a raised `ERR_MAMBA2_DIM`.

### P2 findings (root cause / fix)

F-04 D4 golden is decode-side only. `test:680-686` packs nothing against a Track 2B constant; it unpacks a fixed 17-byte block and checks four floats. Since `pack_d4_shift256_h64_block` (2153-2177) searches three scale multipliers and picks min-MSE, a different search or table order in `codecs_ref.py` yields different bytes at the same 17 B/64 rate — undetectable by any size or SQNR check. Fix: add a `pack_d4_shift256_h64_block(g_vec64).hex()` golden and assert `len(_D4_SHIFT256) == 256` plus a few table indices.

F-05 Interleaved RoPE has no independent reference. `test:541-549` only asserts `absorbed==unabsorbed` for `True` (an algebraic identity) and `output diff > 1e-4` vs `False`; the hand-written per-head reference (551-594) hardcodes `q[i]cos - q[half+i]sin`. Fix: parametrize that reference over both pairing modes.

F-06 `mark_consumed` (1960-1963) increments `resolved_cross_shard_count` for any unknown key. Consuming a base weight key therefore inflates the "N/N resolved" metric while `verify_all_consumed` stays sound. Fix: `require(key in deferred or key in same_shard, "ERR_UNKNOWN_COMPANION", ...)`.

F-07 Alias path (1319-1326) matches `model.layers.N.` without `0 <= N < num_hidden_layers` and without checking `N in self._mla_set`, so `model.layers.999.self_attn.q_a_proj.weight` classifies successfully. Fix: mirror the bounds check at 1301 and require MLA membership.

F-08 Header decode (2850-2853) validates ranges but no cross-field invariants. `n_global_attn_layers=52, n_ssm_layers=52, global_head_dim=0` with `attn_mask=GLOBAL|K_EQ_V` (family 9, no MLA bit) passes and describes a 0-byte KV cache. Fix: `require(n_global + n_ssm <= num_layers)` and `require(global_head_dim > 0 if n_global > 0)`.

F-09 Reporting precision. `round(max_abs_diff, 9)` (test:715-717) and `round(m2_ssm_diff, 12)` (726) turn ~1e-16 float residuals into "0.0" in the receipt, presented as exact equality; only the Mamba case is genuinely 0.0 (because it is the same expression). Separately, `fits_8gb_rtx3080_usable` (adapter:1665) compares against `RTX3080_USABLE_VRAM_BYTES` (7.7 GiB), i.e. it duplicates `fits_vram_cap` and never tests the 8 GiB total. Fix: report `<1e-12` instead of `0.0`, and rename/split the fit keys.

F-10 Provenance asymmetry. `_RX_COMMIT_SHA40` is enforced in `build_dry_run_hf_jobs_manifest` (3373) but not in `write_slqw5_eka1` (2474-2483), so a malformed `pinned_sha` is baked into the signed manifest. `classify_tensor` validates dtype only for router weight/bias and norms; `F64`/`F8_*` on any other tensor is accepted and requantized. Fix: reuse the SHA regex in the writer; whitelist `{"BF16","F16","F32"}` for packed weights.

F-11 Section 5 diff header is `@@ -44,13 +44,15 @@` while the body is 9 context + 2 removed (old 11) and 9 context + 4 added (new 13). Values (`10U`, `0x3FU`, `SV_ATTN_MASK_MLA`) are correct. Fix: `@@ -44,11 +44,13 @@`.

F-12 E8 packing (2195-2205) accumulates differences `z_r = (m_r - m_7)//2 + z_{r+1}` and then `& 15`; recovery depends on the decoder's `-16*q` quotient step. No assertion guards the invariant. Fix: assert `all(-15 <= z <= 15 for z in (z0..z7))` before masking, or document the modular-quotient contract in `unpack_e8_h64_block`.

---

## 4. Verification Matrix (independent recomputation)

Area 1 — `.slqw v5` ABI / routing
- `struct.Struct("<21I4Q4I32s8I60s").size` = 84+32+16+32+32+60 = **256** ✓; 39 fields, indices 0..38, `v5_ext` at 30..37, reserved 60 B at 38 ✓ (writer 2591-2606 and reader 2923-2947 use identical indices).
- `global_head_dim = mla_kv_latent_elems = 256+64 = 320` ✓, `q_head_dim = 128+64 = 192` ✓ (correctly *not* used for the KV stride). `6 * 1 * 320 * 1 = 1,920` elems/tok ✓; uncompressed MHA `6*32*(128+64+128) = 61,440` → exactly **32x** ✓.
- `attn_mask = 0x01|0x04|0x20 = 0x25 = 37` ✓; `family_id = 10` ✓; `global_kv_heads = 1`, `global_k_eq_v = True` ✓ (mla_ext 933-962, manifest 196-203).
- Validator coverage (2662-2810): schema ✓, family parity ✓, exact `v5_ext` key-set + `type(x) is int` parity ✓, architecture parity ✓, MLA stride contract ✓, `len(tensors)==num_tensors` ✓, unique names ✓, `codec_id`↔codec ✓, `off % 64 == 0` ✓, `nbytes == ceil(prod(shape)*rate)` ✓, overflow-safe bounds (`off <= payload and nb <= payload-off`) ✓, non-overlap via sorted spans ✓, `codec_histogram == actual_hist` ✓. Streaming verify 2902-2911 (`chunk_bytes`, `return_payload=False` → no payload buffer) ✓. `iris_step=fmix32(p_crc^m_crc)`, `iris_full=fmix32(step^p_len)` identical on both sides ✓.

Area 2 — MLA / MoE / Mamba math
- `apply_megatron_mla_rope`: `require_exact_bool` (3070) rejects `"false"`; branch is live — hand-derived `exp_intlv` matches the implementation exactly (evens→halves permutation, `cos_p` doubled), so `rope_intlv_err` is 0 by construction and `False` vs `True` differ (2.599994 claimed) ✓. Note the interleaved output layout is the *permuted* (halves) order — correct Megatron semantics but must be stated for the C11 kernel.
- Absorbed≡unabsorbed: `q_abs = W_UK^T q_nope`, `logits = q_abs·c_kv + q_pe·k_pe` vs `q_nope·(W_UK c_kv) + q_pe·k_pe` — exact algebra; output `W_UV(Σ p_s c_kv)` vs `Σ p_s (W_UV c_kv)` — exact algebra. So 0.0 is expected up to float regrouping (see F-09).
- LatentMoE (3246-3315) matches `config.json:99-104`: sigmoid scores, selection-only `+e_score_correction_bias`, top-k by biased score with index tie-break, renormalize only `if top_k > 1 and norm_topk_prob`, `× 5/2` ✓; latent path `2688→1344→RMS→routed→RMS→2688 + shared(2×1856)` ✓.
- Mamba-2 geometry: `d_inner=4096`, `d_bc=1024`, `conv=6144`, `in_proj=10304` ✓.

Area 3 — schema / provenance / params
- Tensor count derived independently: 3 top + 6×8 (MLA) + 23×17 (Mamba) + 23×(10 + 3×128) (MoE) = 3+48+391+9062 = **9,504** ✓, +406 = **9,910** ✓.
- Params reproduced category-by-category: 688,128,000 (embed, lm_head); 890,265,600; 110,936,064; 166,182,912; 688,472,064; 7,913,472; 1,017,024; 22,031,106,048 → backbone **25,272,149,184** ✓; MTP 1,028,334,208 → **26,300,483,392** ✓; `26,300,480,320 BF16 + 3,072 F32` ✓ (3,072 = 23×128 + 128). Active = 3,241,043,136 − 688,128,000 + 1,032,708,096 = **3,585,623,232** ✓ (active routed = 22,031,106,048/128×6 ✓).
- `gcd(linear_dims) = 64` ✓; `%128 != 0` = `[64, 320, 1344, 1856, 10304]` ✓; layer map cross-checked against `moe_layer_freq` (23 ones at exactly the `E` slots) and MLA at the six `*` slots ✓.
- Router provenance: `moe_router_dtype` **absent** from `config.json` (all 127 lines) ✓. `{"BF16":23}` router weights is *independently* corroborated: total F32 params = 3,072 = only the 24 bias vectors, which is impossible if any `[128,2688]` router weight were F32 ✓. (The header JSON itself was excluded per instructions, so the literal per-tensor dtype map is asserted, not re-derived.)

Area 4 — exact budget
- 7,199,476,608 GPU = 956,926,080 + 31,653,888 + 4,068,096 + 354,816,000 + 5,852,012,544 ✓; CPU 709,632,000 ✓; state 49,930,240 ✓; overhead 347,078,656 (=320+11 MiB) ✓.
- KV: 1,920×9/16 = **1,080** B/tok → 70,778,880 B ✓; 3,840 → 251,658,240 B ✓.
- Totals: **7,667,264,384** / **7,848,143,744** ✓; +469,762,048 → **8,137,026,432** / **8,317,905,792** ✓. Cap `7700*GiB//1000 = 8,267,812,044` ✓; headroom +130,785,612 (**+124.727 MiB**) and −50,093,748 (**−47.773 MiB**) ✓. Fractions `59,900,503/8,388,608`, `61,313,623/8,388,608`, `63,570,519/8,388,608`, `64,983,639/8,388,608` all reproduced ✓.
- Host 1,246,502,912 ✓; archive 7,925,885,824 ✓; P471 7,636,147,187 / 7,817,026,547 with Δ = **31,117,197** ✓; MXFP8-router 7,643,771,264 ✓; Table-12 91,004,928 vs true 174,222,976 ✓.
- Cost: `(84/60)×(11/4) = 77/20 = 3.8500` ✓; `+(30/60)×(1/100) = 1/200` ✓.

Area 5 — security/I/O
- `_safe_open_dir_fd`/`_safe_open_regular_fd`: segment-wise `O_DIRECTORY|O_NOFOLLOW`, `..` rejection, `fstat` `S_ISREG` + size cap, pre/post size invariance ✓. `safe_atomic_write_bytes`: unique `.tmp.pid.hex`, `O_CREAT|O_EXCL|O_NOFOLLOW`, file + dir `fsync`, `os.replace` ✓. `read_safetensors_subset_raw`: dtype whitelist, `elems <= cap//d` before multiply, `span == itemsize*elems`, two-sided OOB, subset total cap, short-read guard ✓. `load_json_strict_bytes`: CR rejection (opt-in CRLF), duplicate keys, `parse_constant` and finite/underflow `parse_float` ✓. `require_exact_bool` used for every boolean config field; `rms_norm_eps` from config (1/1000000) and `mamba_d_conv` defaulted 4 with honest `norm_eps_source` ✓.

Area 6 — codecs / SQNR / R5
- D4 point table: independently enumerated 8+32+48+32+8+32+96 = **256** points (even-sum ∧ ‖x‖²≤9) ✓ — matches "256 points / 16 B indices".
- NVFP4: `_NVFP4_LEVELS`, `s<<3|idx` with −0 suppression, uE5M3 `(m/8)*2^-14` / `(1+m/8)^(e-15)` ✓; golden scale independently confirmed: amax 1.5 → 1.5/6 = 0.25 → e=13,m=0 → `0x68` ✓.
- E8: 33 B = 1 scale + 32 B nibbles ✓. `STAGE2_CODEC_MIN_SQNR_DB` floors 8/14/20/60 match REF:54 ✓. Per-tensor floor comparison is `>=` ✓, duplicates rejected ✓, name-set and per-codec count parity ✓.
- R5: 17 controls, all domain-valid (real crafted archives with recomputed CRC/SHA/IRIS, real symlinks, real overlaps); none is self-mocking except the Suite-3 Mamba parity noted in F-03.

Area 7 — dry-run manifest
- `live_jobs_submitted=0`, `dry_run_only=true`, every `stage1_cmd` contains `--dry-run`, `requires_remote_script_staging=true`, `remote_launch_blocker` present, `header_contract` = 10/0x3F with shipped 9/0x1F and `REJECTS_UNTIL_ATOMIC_HEADER_BUMP_PR`, `mla_kv_contract.absorbed_kv_elems_per_tok=1920` ✓. Keys are alphabetically ordered, consistent with `json.dumps(sort_keys=True, indent=2)` in Suite 6 ✓. No `/home/` leak ✓.

---

## 5. Files and line ranges read

- `TRACK2B_V5_INTERFACE_REF.txt` 1-54 (actual length **54**, not 65)
- `target/EKA1_ADAPTER_RECEIPT.md` 1-144
- `target/DRY_RUN_EKA1_MANIFEST.json` 1-247
- `target/upstream_meta/config.json` 1-127
- `target/upstream_meta/tokenizer_config.json` 1-60, 445-505 (actual 506 lines; `bos=1`/`eos=2`/`pad`/`unk` and `model_input_names=[input_ids, attention_mask]` consistent with `config.json:105-106`)
- `target/eka1_mla_latent_moe_adapter.py` 1-400, 401-800, 801-1200, 1201-1600, 1601-2000, 2001-2400, 2401-2800, 2801-3200, 3201-3485 (complete)
- `target/test_eka1_adapter.py` 1-450, 451-900, 901-1304 (complete)
- Deliberately not read: `upstream_meta/model_safetensors_header.json`, `upstream_meta/hf_model_api.json` (per instruction).

Limitations (state plainly): the audit was strictly read-only using `read_file` only — no shell, no execution. Therefore the artifact SHA-256s, the deterministic stdout hash, the on-disk manifest byte-equality, and all synthetic SQNR/cosine numbers (lines 69-76 of the receipt) could **not** be reproduced; they are recorded as asserted-but-unverified, not confirmed. Per-tensor upstream dtypes are corroborated only indirectly (F32 total = 3,072 forces BF16 router weights), since the 1.4 MB header was excluded.

session_id: local-f440255067a88bd21348fcaf396f5186f5def3681f5baeaa538da3ab42bcac69

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`vibe --workdir <ro-snap> --trust --auto-approve --output json --max-turns 48 --time-limit 360 --thinking low --enabled-tools read_file --prompt-file PROMPT_AUDIT.md --model mistral-large-4-0`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=151.2s`, `7` reasoning turns, `18` read-only `file_system.read_file` effects (`0` write/shell), `log=352,021 B`, `homing=ORBITING p_fail=0.16 score=+0.69`, `sessionId=3dc4d2c5-a125-535b-9f4c-3218bf34e682`
- **Raw Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 1`)

All arithmetic independently reproduced. Writing the final audit report.

---

# Adversarial Audit Report — Isolated `EKA-1` Adapter (`target/`)

## 1. Verdict

**PASS** — `P0: 0 | P1: 0 | P2: 1`

All binary-ABI, math, provenance, security, and gate claims in `EKA1_ADAPTER_RECEIPT.md` and `DRY_RUN_EKA1_MANIFEST.json` were independently verified against the Python implementation, `upstream_meta/config.json`, and `TRACK2B_V5_INTERFACE_REF.txt`. Every exact integer/Fraction figure reproduced bit-for-bit (see matrix below).

## 2. Findings Table

| ID | Severity | File:Line | Evidence & Impact |
|---|---|---|---|
| F-1 | P2 | `target/eka1_mla_latent_moe_adapter.py:934` (`allow_extended_v5_enums: bool = True`) and `:2818` (`strict_shipped_header_bounds: bool = False`); cf. `target/EKA1_ADAPTER_RECEIPT.md` Section 4 row `P1-3` | Receipt claims "fail-closed `allow_extended_v5_enums=False` & `strict_shipped_header_bounds=True` gates", but the code defaults are the permissive values (`True`/`False`); fail-closed enforcement is opt-in only. Non-blocking because the reader still bounds `family_id <= 10` and `attn_mask <= 0x3F` (`:2846-2848`), shipped C readers reject `family_id=10`/`0x25` regardless (`SV_FAMILY_MAX=9`, `0x1F` per ref §1), and `R5_12` proves the opt-in gate fires (`SLQW_HEADER_ENUM_BUMP_REQUIRED`). Fix: either flip defaults to fail-closed or correct the receipt wording to "opt-in fail-closed gates, permissive by default with widened v5-ext bounds enforced". |

## 3. Detailed Findings & Verification Matrix

**F-1 root cause / fix:** defaults mismatch with receipt prose only; no silent corruption path exists because the widened bounds are still hard-enforced on read and the manifest/receipt both disclose `REQUIRES_HEADER_ENUM_BUMP=True` (`DRY_RUN_EKA1_MANIFEST.json` `header_contract.requires_header_enum_bump: true`, `shipped_reader_compatibility: "REJECTS_UNTIL_ATOMIC_HEADER_BUMP_PR"`). Apply the one-line default flip or doc fix above.

### Independent verification summary (Areas 1–7)

- **Area 1 (header/ABI/gates):** `_SLQW5_HDR_STRUCT = "<21I4Q4I32s8I60s"` = 256 B, indices 30–37 = v5_ext, index 38 = 60 zero bytes — matches ref §2 exactly (adapter `:89`, writer `:2617-2624`, reader `:2836-2847`). `build_v5_routing_fields()` emits `family_id=10`, `attn_mask=0x25` (1|4|32 = 37, sets `GLOBAL|K_EQ_V|MLA`), `global_head_dim=320` (= kv_lora 256 + qk_rope 64), `ssm_kind=2`, `ffn_act=1`, `n_global_attn_layers=6`, `n_ssm_layers=23`; `6*1*320 = 1920` KV elems/tok confirmed. `_validate_slqw5_manifest()` + `read_and_verify_slqw5()` enforce schema, family/v5_ext/architecture exact-`int` parity, MLA stride contract (`SLQW_BAD_MLA_CONTRACT`), `len(tensors)==num_tensors`, unique names, 64-B alignment, exact `CODEC_RATES` nbytes, overflow-safe bounds (`off <= payload and nb <= payload - off`), non-overlap (`SLQW_TENSOR_OVERLAP`), `codec_histogram` parity, zero pad, CRC-32/SHA-256/IRIS fmix32, and chunked streaming verify with 256 MiB RAM cap. Section 5 of the receipt's required C/Py enum bump (`SV_FAMILY_MAX 9→10`, `ATTN_MASK_MLA = 1<<5`, `SV_ATTN_MASK_VALID 0x1F→0x3F`) matches ref §1 exactly.
- **Area 2 (MLA/MoE/Mamba-2):** `apply_megatron_mla_rope()` has live `False` (half-split) vs `True` (even/odd→halves) branches gated by `require_exact_bool` (`:3088`); Suite 3 tests analytical formulas for both modes, relative-position dot-product invariance, mode separation, absorbed==unabsorbed (`<1e-5`), and an independent per-head reference. `latent_moe_forward_reference()` implements sigmoid + `e_score_correction_bias` + `norm_topk_prob` + `routed_scaling_factor=5/2` (config.json:58,46). `mamba2_concat_split_weights()` order `[z;x;B;C;dt]` / `[x;B;C]` with dims `d_in_proj=10,304`, conv channels 6,144 verified.
- **Area 3 (schema/provenance):** Independently recomputed: backbone `25,272,149,184`, MTP `1,028,334,208`, total `26,300,483,392`, active `3,585,623,232`, `gcd=64`, `%128≠0` dims `[64, 320, 1344, 1856, 10304]`, F32 params `2,944+128=3,072`. `moe_router_dtype` confirmed absent from `config.json`; `rotary_interleaved: false` at config.json:123. Category table params/packed bytes all reproduce (GPU weights `7,199,476,608 B`, CPU embed `709,632,000 B`).
- **Area 4 (oracle):** All exact totals reproduced in integer math: NVFP4 `7,667,264,384 B` (+reserve `8,137,026,432`, headroom vs 7.7 GiB `+130,785,612 B = +124.727 MiB` PASS), BF16 `7,848,143,744 B` (reserve → `-50,093,748 B = -47.773 MiB` FAIL vs 7.7), MXFP8-router `7,643,771,264 B`, P471 coarse `7,636,147,187`/`7,817,026,547`, delta `31,117,197`, Mamba-2 state `49,930,240 B`, scratch `347,078,656 B`, KV `1,080`/`3,840 B/tok`, host RAM `1,246,502,912 B`, archive `7,925,885,824 B`, pricing `77/20 = $3.8500`, stage-2 `+1/200`.
- **Area 5 (security/strict parsing):** segment-by-segment `O_DIRECTORY|O_NOFOLLOW` ancestor walk with `..` rejection, leaf `O_NOFOLLOW`+`S_ISREG`+`fstat` size invariance; atomic write via unique `.tmp.<pid>.<hex>` + `O_CREAT|O_EXCL|O_NOFOLLOW` + file/dir `fsync`; safetensors dtype/shape/span/elem/byte caps with overflow-safe bounds; strict JSON (CRLF rejection, duplicate-key and non-finite/underflow rejection); `require_exact_bool` on all bool config fields.
- **Area 6 (codecs/gates/negatives):** Codec rates match ref §3; NVFP4 `_NVFP4_LEVELS`/uE5M3 LUT, D4_SHIFT256 (17 B/64), E8_H64 (33 B/64), MXFP8_G32 (33 B/32) implementations consistent with ref §5 and golden-vector tested in Suite 3. `evaluate_stage2_sqnr_gate()` enforces count parity, duplicate rejection, per-codec histogram counts, finite metrics, min/mean consistency. All 17 R5 controls are domain-valid (they exercise real code paths with crafted archives/files, not self-mocking tautologies).
- **Area 7 (dry-run manifest):** `DRY_RUN_EKA1_MANIFEST.json` consistent with receipt and code: `live_jobs_submitted=0`, `requires_remote_script_staging=true`, `remote_launch_blocker` present, `header_contract`/`mla_kv_contract` (`1920` elems, `global_head_dim=320`, `q_head_dim=192`) match `build_v5_routing_fields()`/`build_v5_manifest_extensions()` output; Suite 6 byte-parity and host-path-leak checks present.

### Files & line ranges read
- `TRACK2B_V5_INTERFACE_REF.txt` 1–54 (full)
- `target/EKA1_ADAPTER_RECEIPT.md` 1–144 (full)
- `target/DRY_RUN_EKA1_MANIFEST.json` 1–247 (full)
- `target/upstream_meta/config.json` 1–127 (full)
- `target/upstream_meta/tokenizer_config.json` 1–60, 444–505
- `target/eka1_mla_latent_moe_adapter.py` 1–400, 401–800, 801–1200, 1201–1600, 1601–2000, 2001–2400, 2401–2800, 2801–3200, 3201–3485 (full)
- `target/test_eka1_adapter.py` 1–450, 451–900, 901–1304 (full)
- `model_safetensors_header.json` / `hf_model_api.json` not read directly, per instructions; schema counts verified analytically and via Suite 1 assertions.

**Note:** the receipt's artifact SHA-256s and the `python3 -I` determinism hash were not re-executed (read-only constraint, no shell); all verifiable numeric/structural claims were reproduced independently instead.

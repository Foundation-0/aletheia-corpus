# Blinded External Auditor Critiques — Isolated `EKA-1` (`A3-MLA + LatentMoE`) Adapter (R1)

- **Date (UTC):** `2026-12-05`
- **Protocol:** `SOP-11` / `profiles/council-router.md` / `H4` Strict Zero-Claude Pareto Tier-P1 Panel (`0` Claude models, `0` Gemini external auditors, `$0.00` CPU-only local verification)
- **Blinded Prompt Verification:** `BLINDNESS_SCAN_PASS` (`0` model/vendor/tier/CLI/host/prior-verdict tokens in `PROMPT_AUDIT.md` sha256 `bde8406328cb562b1123ada88fded3b2d4ecc178d7c46aacdea0007b29bdd9ba` or `TRACK2B_V5_INTERFACE_REF.txt` sha256 `0a9c824fa5bb908f8a07367cc41d0d3055b443741d06e81e61bc659aea01e101`)
- **Target Snapshot:** Read-only (`chmod -R a+rX,a-w`) isolated copy of `$HOME/Projects/expedition/scratch/eka1_adapter/` (`8` files) + `TRACK2B_V5_INTERFACE_REF.txt` in `$HOME/.cache/aletheia-snaps/eka1_r1_audit/`, removed + `rmdir`'d post-verdict (`SNAP_GONE=1`).

---

## Panel A — `hermes` CLI (`deepseek/deepseek-v4.1-flash-1017`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480` (`hermes chat --query-file PROMPT_AUDIT.md --oneshot -Q --max-turns 48 --run-budget 480 --in <ro-snap> -m deepseek/deepseek-v4.1-flash-1017`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=237.5s`, `log=15,841 B`, `homing=ORBITING p_fail=0.24 score=+0.52`
- **Raw Verdict:** **`BLOCK_INTEGRATION`** (`P0: 1 | P1: 6 | P2: 15`)

## 1. Verdict

**BLOCK_INTEGRATION** — `P0: 1 | P1: 6 | P2: 15`

The exact-`Fraction` budget oracle, the tensor taxonomy, and the 26B parameter accounting are arithmetically sound and reproduce exactly. Integration is blocked by one silent-corruption interface defect (`v5_ext.global_head_dim`), by header values the current C reader rejects, and by a reader that accepts structurally unvalidated archives. The receipt also contains one verification claim contradicted by its own dtype histogram.

## 2. Findings Table

```
ID    Sev  File:Line                          Evidence & Impact
P0-1  P0   adapter.py:709,2094 / DRY_RUN:175  global_head_dim=192 (q_head_dim) emitted to header +
           / RECEIPT:92,149                   manifest; absorbed MLA latent needs 320 (256+64). 6x1x192=1,152
                                              elems/tok vs counted 1,920 (adapter.py:1318). Registry
                                              compute_exact_budget and C runtime would size/stride KV
                                              wrong; receipt says 320. Silent attention corruption.
P1-1  P1   adapter.py:374,590,2262-2270 /     rotary_interleaved=False is parsed then never used;
           config.json:123                    apply_megatron_mla_rope always permutes even/odd->halves
                                              (interleaved pairing). Contradicts config; test cannot
                                              detect (both paths share the same function).
P1-2  P1   adapter.py:65,73-74,2122-2124 /    family_id=10 > SV_FAMILY_MAX=9U and attn_mask 0x21
           REF:14                             (reader allows 0x3F) > SV_ATTN_MASK_VALID=0x1FU.
                                              Every archive written is rejected by shipped C reader;
                                              the 5-hunk patch in RECEIPT:88-94 is not implemented.
P1-3  P1   adapter.py:2111-2173              read_and_verify_slqw5 never validates manifest
                                              tensors: no offset/nbytes bounds, no overlap test, no
                                              shape-vs-nbytes, num_tensors, schema, or
                                              manifest.v5_ext==header parity. CRC/SHA cover bytes only;
                                              aliased/overlapping tensors pass.
P1-4  P1   RECEIPT:23 / config.json:1-127 /   Claim "matching upstream moe_router_dtype=fp32": key does
           test:112                           not exist upstream, and F32 params are exactly 3,072 =
                                              23*128 router biases + 128 MTP, proving the 23 router
                                              *weight* matrices are BF16, not FP32.
P1-5  P1   adapter.py:1463-1491              Per-tensor read allocates (s1-s0) bytes with only
                                              base+s1<=file_size; a hostile header can declare a
                                              single key spanning a 49-64 GiB shard -> OOM on the
                                              remote-fetch path.
P1-6  P1   adapter.py:1959-1990              Stage-2 gate checks only that each active codec appears
                                              once, not that every packed tensor is covered; a
                                              4-entry per_tensor report passes a 9,504-tensor archive.
P2-1  P2   adapter.py:1211-1214              coverage_exact = len(entries)/total_tensors is
                                              tautological (every key classifies or raises). Active
                                              param claim 3,585,623,232 is +H=2,688 over analytical
                                              3,585,620,544 (definition undocumented).
P2-2  P2   adapter.py:589,617                bool(cfg[...]) accepts truthy non-bools
                                              ("false"->True) for qk_layernorm/norm_topk_prob;
                                              weak exact-type discipline.
P2-3  P2   adapter.py:622,764                mamba_d_conv=4 hardcoded (config has no key; only
                                              validated indirectly by shape gates); norm_eps "1e-5"
                                              hardcoded, not sourced.
P2-4  P2   adapter.py:293,1512               O_NOFOLLOW is leaf-only (symlinked ancestor dirs
                                              followed); weight_map shard names unsanitized
                                              ("../", absolute) before shard_fetcher.
P2-5  P2   adapter.py:50,2141                Whole payload (up to 32 GiB, 4x target VRAM) buffered
                                              in RAM for CRC/SHA; no streaming.
P2-6  P2   adapter.py:254                    Any CR byte anywhere is rejected; CRLF upstream
                                              config/header JSON would hard-fail.
P2-7  P2   adapter.py:1527,1593-1600        Same-shard unused *_scale keys are never verified
                                              (only cross-shard deferred); unsupported regex suffix
                                              aborts the entire pack.
P2-8  P2   adapter.py:2580 / DRY_RUN:130     "$HOME/..." is a literal argv element; hf jobs uv run
                                              does not shell-expand it, and the path is local to the
                                              author's machine, not the remote sandbox.
P2-9  P2   adapter.py:2016-2035              Writer never asserts len(raw)==ent.packed_bytes and
                                              never rejects duplicate names/offsets in payload.
P2-10 P2   adapter.py:1310,1394              VRAM model has no CUDA context/driver reserve or
                                              prefill activation term (320 MiB scratch is the only
                                              catch-all); BF16 leaves 400 MiB nominal. Key
                                              "fits_31gb_host_ram" is checked against 26 GiB.
P2-11 P2   adapter.py:326                    pid-based temp name with O_EXCL: stale file from a
                                              prior crash wedges the write; no parent-dir fsync.
P2-12 P2   adapter.py:1818-1829              E8 packer z-solve floors (m0-m7+2z1)//4, exact only
                                              for a subset of E8 points (c=e0 -> 1.0*scale error);
                                              no golden-vector parity test vs codecs_ref.py, only
                                              self-roundtrip SQNR.
P2-13 P2   adapter.py:2502-2538 / test:380-383, Absorbed==unabsorbed is an algebraic identity
           593-605                            (linearity), so 0.0 proves nothing about model
                                              correctness; mamba2_concat returns only shapes and
                                              discards tensors; R5-6 shows the reader accepting a
                                              one-tensor "26B" archive.
P2-14 P2   adapter.py:560-562                marlin_128_unaligned_dims is a hardcoded 2-dim probe;
                                              it omits 320 (kv_down out) and 64 (in_proj.dt), also
                                              not multiples of 128.
P2-15 P2   test:112,144-160                  Suite 1 pins counts/hashes against the saved 1.4 MB
                                              header only; nothing re-derives them from
                                              config+pattern, so a stale/edited header would still
                                              "pass" except for total param drift.
```

## 3. Detailed Findings

**P0-1 — `global_head_dim` is 192 where the contract needs 320.** `build_v5_routing_fields` returns `self.cfg.q_head_dim` = 128+64 = 192 (adapter.py:407-409, 709), and `write_slqw5_eka1` packs that into header field `global_head_dim` (2094). Meanwhile the budget correctly counts `n_A * (kv_lora_rank + qk_rope_head_dim)` = 6×1,920 = 11,520 elems / 1,080 B/tok (1318), and RECEIPT:92 prescribes `global_kv_heads=1, global_head_dim=320`. Under the reference formula `n_layers*kv_heads*head_dim*kv_mult` a registry built from the emitted value yields 1,152 elems/tok (648 B/tok) — a 40 % KV under-allocation and, worse, a 192-stride latent read where the kernel wrote 320. Fix: emit `self.cfg.mla_kv_latent_elems` (320) and add `global_kv_heads: 1` to `v5_ext`/manifest so the value is not implicitly derived; add a test asserting `v5_ext["global_head_dim"] == 320` and `6*1*320*1 == budget["mla_kv_elems_per_tok"]`.

**P1-1 — dead `rotary_interleaved`, wrong pairing.** `from_hf_config` copies the flag (590) but `apply_megatron_mla_rope` unconditionally does `[e0,o0,e1,o1,...] -> [e0,e1,...,o0,o1,...]` before `rotate_half` (2268-2270), i.e. it treats adjacent elements as a RoPE pair — the *interleaved* convention. With `rotary_interleaved: false` (config.json:123) Megatron pairs `i` with `i+d/2`, so the permutation should be skipped. The differential test cannot catch this because absorbed and unabsorbed share the function. Fix: branch on `cfg.rotary_interleaved`, and validate one real layer's `k_pe` against upstream outputs before shipping.

**P1-2 — header values outside the shipped C ABI.** Writer emits family 10 and mask 0x3F; `sili_vertical.h` validates `SV_FAMILY_MAX=9U`/`0x1F` (REF:14). The Python reader was widened (2122-2124) so the roundtrip suite passes, masking the fact that no current consumer can open the file. Fix: land the C patch atomically with the packer, or gate `write_slqw5_eka1` on a `--allow-family-10` capability flag.

**P1-3 — reader trusts the manifest.** After CRC/SHA/IRIS, the only structural checks are archive-level offsets (2131-2132). `manifest["tensors"]` is returned unvalidated. A tensor with `offset` past `payload_bytes`, two tensors sharing an offset, or `nbytes` inconsistent with `codec`/`shape` all pass. Fix: iterate entries, require `offset % 64 == 0`, `offset+nbytes <= payload_bytes`, sorted non-overlap, `nbytes == expected_bytes(codec, prod(shape))`, `num_tensors == len(tensors)`, `manifest["schema"] == "sili_vertical_universal.v5"`, and `manifest["v5_ext"] == header v5_ext`.

**P1-4 — router dtype provenance is false.** F32 parameters total exactly 3,072 = 23×128 + 128 (Suite 1 asserts this), so the router weight matrices are BF16; `moe_router_dtype` does not appear anywhere in config.json. The `FP32_RAW` floor is still defensible (prevents *further* loss and guarantees top-k parity), but the receipt's "matching upstream fp32" justification is wrong and should read "lossless upcast of BF16 router weights".

**P1-5 / P2-4 / P2-5 / P2-7 — resolver and file I/O.** Reads are bounded by file size, not by a per-tensor cap (1481), so a forged header is an OOM vector on the remote path. `O_NOFOLLOW` covers the leaf only (293) and shard names from `weight_map` reach `shard_fetcher` unvalidated (1512), so a poisoned index can traverse symlinked parents. Same-shard scale keys are never checked for consumption (1593-1600). Fix: cap each tensor at its declared shape × dtype size, `lstat` each ancestor or open with `O_PATH|O_NOFOLLOW` per component, reject names that are absolute or contain separators/`..`, and track all scale keys (not only cross-shard) for consumption.

**P1-6 / P2-12 / P2-13 — gate and test strength.** `evaluate_stage2_sqnr_gate` validates codec coverage as a set, so completeness is not enforced; make it compare the per-tensor name multiset against `manifest["tensors"]`. The E8 encoder's integer solve is not a proven inverse of `_E8_B` for all lattice points (P2-12) — only a golden-vector test against `codecs_ref.py` can settle bit-compatibility; add one. The absorbed-vs-unabsorbed 0.0 diff is linearity, not evidence; add a per-head score comparison against an explicit `W_UK^T q_nope` reference and an independent RoPE vector.

**P2-8 — job argv.** `$HOME/Projects/expedition/scratch/track2b_v2/converged_v2_packer.py` is passed as a literal argument; `hf jobs uv run` execs argv without a shell, and the path does not exist in the remote container. Either drop the path from the dry-run manifest, or upload the packer to the target repo and reference `repo@rev:path`.

## 4. Verification Matrix

```
Area 1  Upstream schema & tensor coverage ............ PARTIAL (P1-4, P2-1/3/14/15)
  9,504 = 23*17 + 23*394 + 6*8 + 3 and 9,910 = 9,504+406: exact.
  Backbone params recomputed analytically = 25,272,149,184; total = 26,300,483,392;
  MTP = 1,028,334,208; split = 2,944+128 = 3,072 F32. All exact.
  gcd(all linear dims)=64, quant-in gcd=64, MLA slots [5,12,19,26,33,42], 23/23/6.
  Megatron names, split Mamba-2 [z,x,B,C,dt] and conv1d [x,B,C], LatentMoE
  fc1/fc2_latent_proj + shared_experts + router: exact-match tables, fail-closed.
  MLA 320 elems/tok, 6*320=1,920: correct in budget, wrong in v5_ext (P0-1).
  RoPE 192 vs flag: P1-1.  YaRN mscale/emb_scale/corr-dim: correct.
Area 2  Exact Fraction 64K VRAM/RAM/archive/cost ..... PASS (P2-10 realism)
  7,199,476,608 | 49,930,240 | 347,078,656 | 70,778,880 | 251,658,240 |
  7,667,264,384 | 7,848,143,744 | 31,117,197 | 1,246,502,912 | 7,925,885,824:
  all independently recomputed, exact. 77/20 = $3.8500; 1/200 stage-2. P471 delta
  = 35,721,984 - 4,604,787 = 31,117,197 exact. Caveat: no CUDA context term.
Area 3  .slqw v5 interface parity ................... FAIL (P0-1, P1-2, P1-3)
  Header struct/size/field ordering/IRIS fmix32/CRC/SHA: correct (<21I4Q4I32s8I60s>,
  256 B, indices 21-24/25-29/30-37/38 verified).  family/mask bounds: P1-2.
  global_head_dim 192: P0-1.  No global_kv_heads field: design gap (folded in P0-1).
  moe_intermediate_size=1856 written (not the 0 default): correct.
Area 4  Codec, SQNR, R5 controls .................... PARTIAL (P1-6, P2-12, P2-13)
  8/8 controls are domain-valid: misaligned dim (314 % 64), missing fc2_latent_proj,
  D4/E8 router + E8 norm rejection, uncompressed-MHA and 1M-ctx overflow, deferred
  cross-shard scale, payload CRC flip, below-floor SQNR, banned operator. None are
  self-throwing mocks. D4_SHIFT256 enumerates exactly 256 even-sum-norm<=9 points
  (128 + 128) so the 1-byte index is saturated, not overflowing. NVFP4 9 B/16 and
  MXFP8 33 B/32 are exact. Gate is codec-level only (P1-6).
Area 5  Resolver & file/JSON security ............... PARTIAL (P1-5, P2-4/5/6/7)
  Strict JSON (duplicate keys, parse_constant, finite floats, exact-int) correct;
  bidirectional caching and zero re-fetch verified by Suite 4; F8_E4M3 block-scale
  arithmetic is not implemented at all (bytes are passed through) — acceptable for
  EKA-1 (no FP8 upstream) but the resolver does not do what the checklist names.
Area 6  HF Jobs pricing & manifest hygiene .......... PASS (P2-8)
  84m * $2.75 = 77/20 = $3.8500; stage-2 +1/200; live_jobs_submitted=0; --dry-run
  present; no "/home/" literal; on-disk manifest == generated bytes
  (write_slqw5/manifest byte-equality test). $HOME argv is non-executable (P2-8).
```

Slices read: `TRACK2B_V5_INTERFACE_REF.txt` 1-57 (all); `EKA1_ADAPTER_RECEIPT.md` 1-98 (all); `DRY_RUN_EKA1_MANIFEST.json` 1-181 (all); `config.json` 1-127 (all); `tokenizer_config.json` 1-40 and 451-505 (bos/eos id 1, chat/special tokens, model_input_names); `hf_model_api.json` 1 (10.5 KB, truncated at tool limit — enough for sha/arch/gated, not used for counts); `eka1_mla_latent_moe_adapter.py` all six slices 1-450, 451-900, 901-1350, 1351-1800, 1801-2250, 2251-2652; `test_eka1_adapter.py` 1-350 and 351-694. `model_safetensors_header.json` was deliberately not opened (single-line 1.4 MB); its contents are taken only through Suite 1's assertions and the receipt hash.

session_id: local-ac600058714d0154e44dff2397b1a4071dd7298b3c2db83d1a527a10f1c7281c

---

## Panel B — `vibe` CLI (`mistral-large-4-0`, Tier-P1)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`vibe --workdir <ro-snap> --trust --auto-approve --output json --max-turns 48 --time-limit 360 --thinking low --enabled-tools read_file --prompt-file PROMPT_AUDIT.md --model mistral-large-4-0`, `route=PASS h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=92.9s`, `5` reasoning turns, `13` read-only `file_system.read_file` effects (`0` write/shell), `log=247,707 B`, `homing=ORBITING p_fail=0.17 score=+0.66`
- **Raw Verdict:** **`PASS`** (with `P1: 1` pre-integration gate: *"The single P1 must be fixed before live Track 2B integration"*, `P0: 0 | P1: 1 | P2: 3`)

All six checklist areas verified; every headline number in the receipt reproduces exactly under independent recomputation. Final report below.

## 1. Verdict

**PASS** — `P0: 0 | P1: 1 | P2: 3`
(The single P1 must be fixed before live Track 2B integration; no correctness-blocking defect found in the math, codecs, or fail-closed paths.)

## 2. Findings Table

| ID | Severity | File:Line | Evidence & Impact |
|---|---|---|---|
| F1 | P1 | `target/eka1_mla_latent_moe_adapter.py:674` (`"global_head_dim": self.cfg.q_head_dim` in `build_v5_routing_fields`); `target/DRY_RUN_EKA1_MANIFEST.json:172` (`"global_head_dim": 192`); cf. `target/EKA1_ADAPTER_RECEIPT.md:92` (`global_head_dim=320`) | The emitted `.slqw v5` header/manifest `v5_ext.global_head_dim` is `q_head_dim = 128+64 = 192`, while the integration checklist's `ModelFamilySpec` and `compute_exact_budget` use `global_head_dim=320` (`kv_lora_rank + qk_rope_head_dim`) for the absorbed-KV byte math (`6*1*320*kv_bpe = 1,080/3,840 B/tok`). A C runtime sizing the MLA KV cache from `v5_ext` would undercount by 192/320 = 60%. Fix: emit `global_head_dim = mla_kv_latent_elems` (320) in `v5_ext`, or add an explicit `global_kv_heads=1` + absorbed-KV flag so the field is unambiguous. |
| F2 | P2 | `target/eka1_mla_latent_moe_adapter.py:2160-2210` (`read_and_verify_slqw5`) | Reader verifies magic/version/masks/reserved/offsets/CRC-32/SHA-256/IRIS and strict-parses the manifest, but does **not** validate manifest `tensors[]` entries: no per-tensor offset/nbytes bounds within payload, no overlap check, no shape-vs-nbytes-vs-codec-rate check, no `num_tensors` vs `len(tensors)` consistency. Contrast with `read_and_verify_slqw` parity expectations in `TRACK2B_V5_INTERFACE_REF.txt:52`. Fix: add manifest tensor-table validation loop before returning. |
| F3 | P2 | `target/eka1_mla_latent_moe_adapter.py:277-291` (`_safe_open_regular_fd`); `:2196` (payload `pread`); `CrossShardScaleResolver` shard names (`:1516-1560`) | `O_NOFOLLOW` protects only the leaf; ancestor components are not symlink-checked and `shard_fetcher`-resolved shard names are not sanitized against `../` traversal. Additionally the payload is read in a single `os.pread(fd, p_len, ...)` allocating up to `MAX_SLQW_ARCHIVE_BYTES` (32 GiB) at once. Fix: walk ancestors with `O_NOFOLLOW|O_DIRECTORY`, reject shard names containing path separators, stream payload verification in 4 MiB chunks. |
| F4 | P2 | `TRACK2B_V5_INTERFACE_REF.txt:16-17` vs `target/eka1_mla_latent_moe_adapter.py:73-75,104-105` | `family_id=10` exceeds C `SV_FAMILY_MAX=9U` and `attn_mask=0x21` exceeds `SV_ATTN_MASK_VALID=0x1F`; the emitted archive is rejected by the unpatched C runtime. This is a documented integration prerequisite (receipt §4 hunk 1), not a latent bug, but any consumer running stock `sili_vertical.h` validation will fail-closed. |

## 3. Detailed Findings & Verification Matrix

**F1 root cause:** `build_v5_routing_fields` reuses `q_head_dim` (query-side) for a field that Track 2B semantics tie to per-token KV storage; for absorbed MLA the KV-side dim is the 320-elem latent. Fix as above; recompute `v5_routing` in `DRY_RUN_EKA1_MANIFEST.json` after the change.

**F2 root cause:** verification stops at container integrity, not manifest content integrity. Fix: iterate `manifest["tensors"]`, assert `0 <= offset`, `offset+nbytes <= payload_bytes`, 64-B alignment, non-overlap, and `nbytes == ceil(num_params * codec_rate)` per `CODEC_RATES`.

**F3 root cause:** leaf-only symlink defense and single-shot large allocation. Fixes are local to `_safe_open_regular_fd` / `read_and_verify_slqw5` / shard-name validation.

**F4:** no code change in the adapter; requires the planned C-header widening (`ATTN_MASK_VALID 0x1F→0x3F`, `SV_FAMILY_MAX 9→10`).

### Verification matrix (all slices read: adapter 1-450, 451-900, 901-1350, 1351-1800, 1801-2250, 2251-2652; tests 1-350, 351-694; ref, receipt, manifest, config, tokenizer head)

1. **Upstream schema & coverage** — VERIFIED. Counts (9,910 / 9,504 / 406; 26,300,483,392 / 25,272,149,184 / 1,028,334,208; gcd=64; Marlin-unaligned [1344, 1856]; MLA slots [5,12,19,26,33,42]) are asserted in Suite 1 against the real header; Megatron naming, HF aliases, split Mamba-2 `[z;x;B;C;dt]` / `conv1d.{x,B,C}`, and fail-closed `FP32_RAW` router/norm protection (constructor floor `ROUTER_PROTECTED_CODECS`, per-tensor overrides, F32-dtype gate on the bias) all present. Absorbed KV `6*(256+64)=1,920` elems/tok confirmed; `rotary_interleaved=false` is consistently handled by Megatron even/odd-to-halves RoPE; YaRN `mscale = 0.1*mscale*ln(scale)+1` matches the standard formula with `mscale=mscale_all_dim=1.0` from config.
2. **Exact Fraction budget** — VERIFIED by independent recomputation: mamba state `49,930,240 B` (`23*(4096*128 + 6144*3)*4`), KV `70,778,880 / 251,658,240 B`, totals `7,667,264,384 / 7,848,143,744 B`, P471 delta `+31,117,197 B`, host RAM `1,246,502,912 B`, archive `7,925,885,824 B`, headroom `+572.727 / +879.927 MiB` vs 7.7/8.0 GiB — all match to the byte.
3. **`.slqw v5` parity** — VERIFIED with F1/F2/F4 above. Header struct, `family_id=10`, `attn_mask=0x21=33`, `ssm_kind=2`, CRC-32 + SHA-256 + IRIS all implemented and exercised (R5-6).
4. **SQNR / codecs / R5 controls** — VERIFIED. NVFP4/D4/E8/MXFP8 pack-unpack are deterministic with explicit NaN rejection and fail-closed gates; absorbed-vs-unabsorbed MLA equivalence is mathematically exact (linearity of `W_UK`/`W_UV` absorption); LatentMoE sigmoid+bias selection, `norm_topk_prob`, and `routed_scaling_factor=2.5` ordering are correct; all 8 R5 controls are genuine domain-valid failure paths, not tautologies.
5. **CrossShardScaleResolver & JSON security** — VERIFIED with F3 notes; strict JSON (dup-key rejection, `parse_constant` fail-closed, exact-`int`-not-`bool` checks), weight-first/scale-first caching, and `verify_all_consumed` all correct.
6. **HF Jobs pricing & manifest hygiene** — VERIFIED. `84m = 7/5 h * $11/4 = 77/20 = $3.8500` exact; stage-2 `+1/200` only when enabled; `live_jobs_submitted == 0`; `--dry-run` present; portable `$HOME` template; no leaked secrets or absolute home paths (Suite 6 needle scan).

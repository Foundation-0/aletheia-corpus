# Raw External Reviewer Critiques (`tokgroup` Live Preview Audit, `2026-12-05`)

Saved for provenance per `SOP-11`. External prompts were 100% blinded (zero CLI/model/vendor/tier names).

---

## Reviewer A (`qwen` / `qwen4-max`, `rc=0`, `788.0s`)

Audit complete — all lines of the three targets inspected (including the persisted/truncated slices). Findings below are independently verified against the files; I re-derived the lattice moments, budget integers, and ABI struct sizes by hand rather than trusting the self-tests.

---

**Verdict**: `FAIL`

**Severity Counts**: `P0: 1 | P1: 2 | P2: 13`

---

## Findings

### P0-1 — Guaranteed host OOM in the live B2 Pro build (PostTrain-KN float64 full-PLE concatenation)
- **Where**: `siliqwen_pr5/siliqwen/siliqwen4_quant_packer.py:371` (`apply_qwen4_posttrain_kn_torch`, PLE gauge branch); reached via `:824` `stream_pack_hf_checkpoint` (`apply_kn=True` default) and `scripts/run_brev_siliqwen4_build.sh` Stage 3 (`--pack-hf`).
- **Root cause**: `full_ple = torch.cat([state_dict[sk].to(device="cpu", dtype=torch.float64) for sk in shard_keys], dim=0)` materializes **all 128 real PLE shards in float64 on host RAM**. Real table = 128×[1,250,028,128] = 160,003,584×128 ×8 B = **163,843,670,016 B ≈ 152.6 GiB**. The list-comprehension holds 152.6 GiB, then `torch.cat` allocates a *second* 152.6 GiB output (peak ≈ 305 GiB) while the BF16 originals (38.15 GiB) are still referenced. The advertised `g7e.4xlarge` (128 GiB RAM) cannot hold this. The same `cat` runs for `ple_gl_whiten=False` (diagonal KN), so there is no escape path.
- **Repro / counterexample**: `python -m siliqwen.siliqwen4_quant_packer --pack-hf <Qwen4-35B-A3B@849378c8> --out … --sku B2 --device cuda:0` (or launcher `--execute-cloud --confirm-spend-under-10usd`) → host OOM-kill / `MemoryError` during KN, before any tensor is packed. Arithmetic: 152.6 GiB > 128 GiB. The turnkey live build cannot complete.

### P1-1 — `GL(d)^16 → MXFP8` protection invariant is fail-open in the packer/gate path
- **Where**: `siliqwen4_quant_packer.py:144,147` (`PLEOptConfig` defaults `gl_whiten=True`, `mxfp8_ple_proj=False`), `select_codec_and_residency` `ple_overhead_mat → CODEC_E8_H64`, header-emission condition (~620–650); guard `PLE_GL_REQUIRES_MXFP8_PROJ` lives **only** in `siliqwen4_ple_tokgroup.py:171-176` (`PLEOptHeaderV4.__post_init__`); `eval_siliqwen4_gates.py::run_mock_torch_gate_eval` and `run_torch_selftest` use the default config.
- **Root cause**: KN GL-whitens PLE whenever `ple_gl_whiten=True`, but the mandatory "MXFP8 8.25 bpw when GL-whitened" rule (`hf_dataset/data/qwen4_slqw4ple_layout.json` → `header_v4.ple_proj_protection`) is enforced only inside `PLEOptHeaderV4`, which is constructed **only** when `mxfp8_ple_proj` OR centroid layout OR `num_centroids>0`. With defaults (sharded / `e8_ple_offline` / `mxfp8=False` / 0 centroids) **no header is emitted**, `key_proj/value_proj` are packed at E8 4.125 bpw, `FLAG_PLE_GL_WHITENED` is set, and the kill gates return `overall_pass=True`. The release gate eval that produces PROMOTE receipts exercises exactly this unprotected path.
- **Repro**: `eval_siliqwen4_gates.py --mock-eval` → archive has `indirection_flags` bit3 (GL) but `ple.key_proj/value_proj` `codec_id=2` (E8_H64) and no `slqw4ple_header_v4`; `PLE_GL_REQUIRES_MXFP8_PROJ` never raised. (The live shell passes `--ple-mxfp8-proj`, so it is protected there; the gate/default path is not.)

### P1-2 — Real-HF-pack → runtime-load is broken (PLE vocabulary/shard mis-sizing)
- **Where**: `siliqwen4_quant_packer.py:824` (`ple_vocab_per_head=10000224 // 16` = 625,014); `siliqwen4_runtime.py:1686-1688` (`PLENgramEmbedding`: `total_rows = ple_num_heads×ple_vocab_per_head`; `require(rows_per_shard×ple_shards == total_rows)`), `:1713` (`lookup_cpu` re-cats the full table every forward).
- **Root cause**: Real PLE = 160,003,584 rows over 128 shards of [1,250,028,128] with 16 *unequal prime-sized* heads. The packer records `ple_vocab_per_head=625,014` → model `total_rows = 16×625,014 = 10,000,224` (16× too small) and `10,000,224 % 128 = 96 ≠ 0`. `from_archive → build_qwen4_text_model` raises `PLE_SHARD_DIV`; even if divisibility held, mock shard shape [78,126,16] ≠ real [1,250,028,128] → `load_state_dict(strict=True)` fails. `lookup_cpu` also re-cats the entire real table (~82 GB f32) per forward.
- **Repro / counterexample**: after packing a real checkpoint, `SiliQwen4Runtime.from_archive(...)` → `SiliQwen4Error PLE_SHARD_DIV` (78,126×128 = 10,000,128 ≠ 10,000,224). The advertised real-weight pack→verify→decode path cannot complete.

### P2 (non-blocking edge / hardening / doc)
1. **"1.704x" stemming mislabel** — `tokenpage_pr14/docs/QWEN4_LINGUISTIC_PLE_TOKENPAGE.md:11`, `hf_dataset/README.md:62`, `hf_dataset/data/qwen4_cluster_summary.json:11`. Computed at `linguistic_grouping.py:640` / `build_qwen4_clusters.py:561` as `len(ar_raw_set)/light_n` = **trimmed forms 7,836 / stems 4,598 = 1.704**. Prose attaches 1.704x to "6,639 pointed rasm → 4,598 stems", but 6,639/4,598 = **1.444**. Counterexample: 4,598×1.704 = 7,835 ≠ 6,639.
2. **139030 max-context off-by-one** — `build_qwen4_clusters.py:679` / `hf_dataset/data/qwen4_slqw4ple_layout.json:75` hardcode `b2_pro_max_vram_ctx_tokens_q5_d4=139030`. Oracle `fixed_vram=7,777,297,036`; `(8 GiB−fixed−7,680)/5,845 = 139,029.9` → floor **139,029**. 139,030×5,845+7,680+fixed = 8,589,935,066 > 8 GiB by 474 B (`round()` used instead of `floor()` for a "max fits" quantity).
3. **Vacuous round-trip checks (tokenpage)** — `slqw4ple.py:837-840` `quantize_d4_codebook_opt` computes `rec` and `rec2` by the *identical* expression → `rt_err≡0` (`require_ok` can never fail); `:880` `quantize_e8_or_d4_4bit` and `:905` `quantize_mxfp8_proj` return hardcoded `0.0`. `test_tokenpage_ple.py` asserts `max_rt_err==0.0` trivially; no bit pack/unpack is exercised. (Real siliqwen codecs do genuine rt checks.)
4. **"Exact Bit-Parity with Pure-Python Oracle" overclaim** — `siliqwen4_codecs.py:1463`. Torch scale-search multipliers differ from py: D4_15 `(0.55,0.85,1.20)` vs `(0.45,0.65,0.85,1.10,1.40)`; D4_20 `(0.45,0.70,1.05)` vs `(0.35,0.50,0.70,0.95,1.25)`; E8 `(1.6,2.4,3.4)` vs `(1.4,2.0,2.8,3.8)`. Fix A torch uses raw `frexp(amax)` vs py `ceil_pow2(amax)` → `q_shift` differs by 1. No cross-parity test; each path is self-consistent (archives valid) but the parity claim is false for some inputs.
5. **`--enable-sililoop` launcher no-op** — `run_brev_siliqwen4_build.sh:43,77` sets `ENABLE_SILILOOP=1` and dry-run prints "SiliLoop opt-in=1", but Stage 3 never forwards it and the packer CLI has no such flag (only runtime CLI `:2306`). Documented "reserved", fails safe (off), but plan output is misleading.
6. **Stage 5 verification can silently no-op** — `run_brev_siliqwen4_build.sh:244` `for slqw_f in "${RELEASE_DIR}"/*/*.slqw; do [[ -f ]] || continue`. No `nullglob`/count assertion: if `brev copy` nests `out_bundle/` (3-level path), the 2-level glob matches nothing, every iteration `continue`s, and the script exits 0 having verified **zero** archives. It also overwrites the pulled `STAGE1_VERDICT.json` (gate schema) with the `--verify` summary schema.
7. **Non-strict JSON / unvalidated cluster IDs (tokenpage scripts)** — `build_qwen4_clusters.py:799` parses `tokenizer.json` with plain `json.loads` (no dup-key/NaN/-0.0 rejection despite in-package `load_json_strict`); `diagnose_real_qwen4_ple.py:111` `_read_json_file` / `SafeTensorsReader.header` accept NaN/Infinity; `:402` `out_cids[int(tid)] = int(cid)` has no range/bijection check — a **negative `token_id` silently wraps** (`list[-1]`) and duplicates overwrite, corrupting coherence stats without error.
8. **`SafeTensorsPreReader` missing size/overlap validation** — `siliqwen4_codecs.py` `SafeTensorsPreReader.__init__` checks `0≤off0≤off1` and `data_offset+off1≤file_size` but **not** `(off1−off0)==prod(shape)×itemsize` nor monotonic/non-overlapping tensors. Malformed header passes the reader and crashes later at `torch.frombuffer(...).reshape(shape)` (`RuntimeError`) rather than a structured fail-closed error. (Header JSON *is* strict for dup/NaN ✓.)
9. **SLQW4PLE sidecar framing placeholders / partial manifest verification** — `quant_packer.py:642-644` writes `num_descriptors=cfg.vocab_size` (not n-gram group count), `payload_crc32=0`, `payload_sha256=0×32`; `ple_tokgroup.py::verify_manifest_dict` cross-checks only mode/hdim/flags vs `header_hex`, not centroids/payload_bytes/payload_crc/sha/dtype. Header payload-integrity fields are decorative (outer `.slqw` container *does* verify payload CRC/SHA ✓).
10. **Cross-repo `active_head_dim` divergence** — `ple_tokgroup.py:162` accepts `(8,16,32,64,128)`; tokenpage `slqw4ple.py:121` accepts only `(16,32,64,128)`. A siliqwen-produced `hdim=8` header is rejected by tokenpage `from_bytes` (`PLE_HDR_HDIM`). Latent shared-ABI range mismatch (no current producer uses 8).
11. **Stale SiliLoop param comment** — `siliqwen4_codecs.py::compute_sililoop_vram_delta` comment claims 8L = 10,461,184 params; formula yields 4,325,376+1,376,256+1,966,080+3,194,880+4,096 = **10,866,688**. `under_60mb` gate still passes; comment is wrong.
12. **LICENSE attribution** — `hf_dataset/LICENSE:190` appendix reads "Copyright 2026 Alibaba Cloud" for a Moissanite Labs / Foundation-0 / ahrazzle dataset. Upstream Qwen attribution is correctly in `NOTICE`, but the LICENSE doesn't state the dataset's own copyright.
13. **"GPU diagnostic" label** — `tokenpage_pr14/scripts/diagnose_real_qwen4_ple.py` (and hf copy) is pure NumPy/CPU (no torch/cupy); README/docs call it a "streaming GPU diagnostic (~60-150 s)". The estimate is CPU-BLAS-on-cloud-instance; compute never touches the GPU.

---

## Verified Clean Checks
- **Descriptor ABI**: 64-bit pack/unpack widths (2/22/16/24) match `qwen4_slqw4ple_layout.json`; round-trip + negative controls pass in both repos; `0xFFFF` centroid sentinel correct (host tier uses a separate u16 map, so 65,536 host centroids is consistent).
- **`PLEOptHeaderV4`**: `<8sBBHBBH3IIQQII32s40s` = exactly 128 B, little-endian, no padding; field order/CRC-zeroing identical across repos; header CRC-32 self-framing verified; GL→MXFP8 guard correct *when a header is emitted*.
- **D4+(1/2)^4 256-ball**: independently re-derived shells {8,32,48,64,104}=256, D¹=D³=0, D²=432·I₄ (double-sign-flip + permutation symmetry); exact `Fraction` proof; D4/4D4 (256 cosets), D4/4D4* (64), E8 decoders, S³ 5-design (E[u⁴]=1/8, E[u²v²]=1/24) all confirmed.
- **Budget integers** (recomputed, consistent across tokenpage/siliqwen/layout JSON): B2 `gpu_weights=7,368,336,012`, `cpu_weights=13,491,170,304`; SLQW4PLE `gpu_addition=167,759,744` (159.99 MiB), `vram_64k=7.8291 GiB` (175 MiB free); Q5 85/165 B/tok, 128K free 44.36/34.36 MiB; host tier15 5.9607 / tier20 6.5567 GiB; `tiered_host_kv_1m_indexer_vram_mib=85.01` = (1 Mi×85 + 7,680 tail)/MiB ✓.
- **Vocab/cluster sums**: 248,044+33+243 = 248,320; codepage/cluster/multi sums = 248,320 / 82,758 / 35,068 / 200,630 (80.79%); dotless collision (6,639−5,125)/6,639 = 22.80% ✓; bijections enforced.
- **`.slqw v4` container**: 256-B header, monotonic non-overlapping offsets, per-tensor + payload CRC-32/SHA-256, IRIS fmix32, zero-pad check, pre/post `fstat`, `O_DIRECTORY|O_NOFOLLOW` ancestor walk (root `/` + relative handled), `O_CREAT|O_EXCL|O_NOFOLLOW` atomic writes with FD cleanup, strict JSON (dup/NaN/-0.0/underflow/CRLF) — fail-closed.
- **Kill gates**: `is True` / exact comparisons; receipt re-derivation + archive-SHA binding; 9 R5 negative controls trip.
- **Shell**: `set -euo pipefail`, per-flag `$#` checks, SKU whitelist, `--execute-cloud` + `--confirm-spend-under-10usd` double guard, `trap cleanup EXIT`, dry-run default, nested `brev exec` quoting/escaping correct (`\${…}` deferred, `${…}` local).
- **PostTrain-KN algebra**: diagonal gauges preserve W₂@W₁ / E@Wᵀ (symbolically verified); SiliLoop `alpha_0=0` identity, atomic NaN rejection, Shadow-GDN read-only (KV len not doubled).
- **Q5 Fix A**: int64 radix bounds (no overflow), 0-ULP order/split invariance, causal block bounds (`visible_blks=(cur_pos+1)//4`, rolling tail unmasked), `asym_bg_lambda=0.0` default.
- **NVML**: no fabricated CPU telemetry, `nvmlShutdown` only after thread join, pre-exit `summary()` guard.
- **Hygiene**: no bare `assert`s (`require`/`unittest`), no hardcoded secrets/host paths/internal IDs in targets, tests set `CUDA_VISIBLE_DEVICES=""` / `HF_HUB_OFFLINE=1`.

**Verification limits**: read-only audit (no execution, per plan mode); `siliqwen/mxfp8.py` and `v2_u1.py` are imported by `siliqwen4_codecs.py` but lie outside the 11-file snapshot (assumed present in the full repo); the 5.64 MB Parquet binary was excluded per the task (its SHA/bijections were pre-verified). The snapshot's own `qwen_audit.log`/`vibe_audit.log`/`vibe_verdict.md` were treated as untrusted data and did not influence these findings.

---

## Reviewer B (`vibe` / `mistral-large-4-0`, `rc=0`, `152.2s`)

All four batches read in full. Audit complete.

## Verdict: FAIL

**Severity Counts:** `P0: 0 | P1: 1 | P2: 3`

## Findings

**P1 — `siliqwen_pr5/scripts/run_brev_siliqwen4_build.sh:196-226` (Stage 3 `brev exec` heredoc): live `--execute-cloud` path crashes under `set -u` due to locally-expanded remote variables.**
The remote command is a local double-quoted string, so `\\${s}`, `\\${CLUST_ARG}`, `\\${TOK_JSON}`, `\\${DIAG_ARG}` are parsed as `\` + *local* parameter expansion. None of `s`, `CLUST_ARG`, `TOK_JSON`, `DIAG_ARG` is defined in the local shell, and line 8 sets `set -euo pipefail`, so the first expansion aborts with `bash: s: unbound variable` (or `CLUST_ARG: unbound variable`) the moment Stage 3 runs. Repro: `bash -c 'set -euo pipefail; s2=""; brev() { :; }; for s in B2; do :; done; echo "x \\${s}";'` → `s: unbound variable`. Only the spend-gated live path is affected (dry-run default exits at line 170 before Stage 3), but a live build can never start. Fix: escape as `\\\${s}` (or single-quote the remote script) so the variables expand remotely.

**P2 — `tokenpage_pr14/scripts/diagnose_real_qwen4_ple.py:96-115` (`_resolve_safetensors_target`): symlink containment checks only blob *names*, not location.**
It verifies `resolved.parent.name == "blobs"` (or `blobs/<2hex>`) but never anchors the resolved path to the model/cache root, so a symlink like `model_dir/x.safetensors -> /attacker/controlled/blobs/<64-hex>` passes. The sibling implementation `siliqwen_pr5/siliqwen/siliqwen4_codecs.py:496-520` (`_resolve_safetensors_path`) does it correctly with `resolved.relative_to(blobs_dir)`. Impact is limited (user-run local diagnostic), hence P2.

**P2 — Cross-repo `PLEOptHeaderV4` validation mismatch on `active_head_dim`.**
`tokenpage_pr14/tokenpage_ple/slqw4ple.py:147` allows `(16, 32, 64, 128)`; `siliqwen_pr5/siliqwen/siliqwen4_ple_tokgroup.py:157` allows `(8, 16, 32, 64, 128)`. A header with `active_head_dim=8` is accepted by the siliqwen parser but rejected by the tokenpage parser — the shared ABI is not identical across repos. Struct format `<8sBBHBBH3IIQQII32s40s` (128 B), magic, flags, and descriptor packing are otherwise bit-identical and consistent with `hf_dataset/data/qwen4_slqw4ple_layout.json`.

**P2 — `tokenpage_pr14/tokenpage_ple/slqw4ple.py:918-921` (`quantize_d4_codebook_opt`): tautological round-trip check.**
`rec` and `rec2` are computed by the identical expression, so `rt_err` is always exactly `0.0` and the `D4_RT_ERR` guard can never fire. The codec is deterministic so the round-trip genuinely is exact, but the check verifies nothing beyond determinism of one expression.

## Verified Clean Checks

- **SLQW4PLE ABI parity**: 64-bit descriptor pack/unpack (`[63..62] tier, [61..40] page, [39..24] centroid, [23..0] slot`), 22/16/24-bit range guards with bool-vs-int rejection, and the 128-B `PLEOptHeaderV4` struct (CRC-32 over zeroed header field, magic/version/reserved checks, GL⇒MXFP8 fail-closed guard) are identical across `tokenpage_ple/slqw4ple.py`, `siliqwen4_ple_tokgroup.py`, and `hf_dataset/data/qwen4_slqw4ple_layout.json`.
- **Exact D4 math**: shifted D4+(1/2)^4 256-ball shell counts 8/32/48/64/104, D¹=D³=0, D²=432·I₄ verified by exact `Fraction` code in both repos; prime-sum anatomy 160,003,086 active rows, 498 dead rows, 40,960,917,504 BF16 bytes = 38.1478 GiB all reconcile.
- **B2 Pro budget arithmetic**: GPU addition 17,301,504 + 139,644,800 + 10,813,440 = 167,759,744 B = 159.99 MiB < 180 MiB; 64K free 175.00 MiB; host RAM tier-20 6.5567 / tier-15 5.9607 GiB; Q5 indexer 85/165 B/tok = 10×34/4 and 10×66/4 — all internally consistent and matching the published JSON.
- **Security/fail-closed I/O in siliqwen**: `O_DIRECTORY|O_NOFOLLOW` ancestor walk with FD cleanup on all error paths, `O_CREAT|O_EXCL|O_NOFOLLOW` tmp writes, pre/post `fstat` identity checks, SafeTensors header offset bounds (`0 ≤ off0 ≤ off1 ≤ payload_limit`), strict JSON (dup keys, NaN/Inf, -0.0, underflow, CRLF all rejected), `.slqw v4` verifier with overflow-safe bounds, per-tensor CRC, payload CRC-32/SHA-256, IRIS, and verdict gates checked with `is True`.
- **Kill gates** (`eval_siliqwen4_gates.py`): all gates fail-closed (`is True`, `== 0.0`, bool-typed inputs enforced), R5 negative controls trip each gate individually, receipt re-derivation + archive SHA binding present.
- **Launcher (dry-run path)**: `set -euo pipefail`, per-flag `$# -ge 2` checks, `--execute-cloud` requires `--confirm-spend-under-10usd`, `trap cleanup EXIT`, Stage 4→5 path glob parity — all correct.
- **Hygiene**: zero bare `assert`s (AST-enforced in tests), LF-only, honest real-vs-synthetic-vs-pending-cloud scope separation in both READMEs, Apache-2.0 LICENSE/NOTICE compatible with MIT-licensed tokenpage attribution, SiliLoop off by default (`ENABLE_SILILOOP="0"`), `asym_bg_lambda=0.0` default, causal bounds in the Q5 mask correct (`visible_blks = (cur_pos+1)//4`, rolling tail unmasked).

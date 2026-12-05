# Concurrent Blinded 2-Arch Non-Claude Audit (`SOP-11` / `SOP-11b`): Live `qwen4-tokgroup` Releases (`tokenpage#14`, `siliqwen#5`, `qwen4-linguistic-tokenpage-ple`)

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-tokgroup-r1` (`#6417`) per `SOP-11` / `SOP-11b` (`0` Claude `H4` enforced fail-closed, `0` Gemini external auditors, `$0` CPU-only local verification, read-only isolated snapshot `$HOME/.cache/aletheia-snaps/tokgroup_live_audit/` deleted post-verdict).
- **Overall Release Wave Verdict:** **`FAIL`** (`P0: 2 | P1: 3 | P2: 14` across the 3-target wave)
  - **`Moissanite-Labs/tokenpage#14`** (`feat/qwen4-linguistic-ple-tokenpage @ 8d4cfa19e429fd0decc4841bb4c1f01bcd975a1c`, `9` files, `4,162` lines): **`PASS` (`P0: 0 | P1: 0 | P2: 5`)**
  - **`ahrazzle/qwen4-linguistic-tokenpage-ple`** (public HF dataset rev `97ca131b8d5dbece36aac15d4c9ecd5b73467589`, `248,320` rows): **`PASS` (`P0: 0 | P1: 0 | P2: 5`)**
  - **`Moissanite-Labs/siliqwen#5`** (`feat/siliqwen4-bankai-8gb @ ff2cd23755af24757bfbbbc4fd61b1d7d3ce187f`, `11` files, `+9,290/-0`): **`FAIL` (`P0: 2 | P1: 3 | P2: 9` — HOTFIX REQUIRED BEFORE LIVE BREV `B2 Pro` BUILD)**

---

## 1. External Cross-Family Auditor Panel (`H4` Zero-Claude Enforced)

| Reviewer CLI | Model | Isolation & Flags | Runtime / Exit | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `qwen` | `qwen4-max` | `--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s` | `788.0s`, `rc=0` | `FAIL` (`1\|2\|13`) | `P0-1`, `P1-1`, `P1-2` + all `13` `P2` items verified (`1` minor sub-note in `P2-6` corrected: Stage 5 `--verify --verdict` reads rather than overwrites `STAGE1_VERDICT.json`). |
| `vibe` | `mistral-large-4-0` | `--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 480` (`39` `read_file` calls) | `152.2s`, `rc=0` | `FAIL` (`0\|1\|3`) | `3` `P2` items verified; `vibe` `P1` on `run_brev_siliqwen4_build.sh:196-226` refuted by direct `bash -euo pipefail` execution (`\${s}` has single backslash inside `"..."` so expands remotely, not `\\${s}`). |
| Coordinator Cross-Check | Independent host verification | Direct source inspection + exact arithmetic + `3x -I` + `audit-check` + `pyarrow` | Local CPU `$0` | — | Confirmed `qwen` `P0-1`, `P1-1`, `P1-2` and added verified **`P0-2`** (`pack_tensor_torch` `152.59 GiB`/shard `D4_SHIFT256` OOM) and **`P1-3`** (`SLQW4PLE 159.99 MiB + Q5-D4 @ 128K` exceeds `8 GiB` by `115.63 MiB`). |

---

## 2. Independent Deterministic Verification Matrix

| Target | Check | Result / Digest |
| :--- | :--- | :--- |
| **`tokenpage#14`** | `tests/test_tokenpage_ple.py` (`3x -I`: `-I -B`, `-I -O -B`, `-I -B -W error`) | **`7/7 OK`** (`3/3` runs) |
| **`tokenpage#14`** | `scripts/build_qwen4_clusters.py --self-test` (`3x -I`) | **Bit-exact** `1831c9cfb0dc2f1a522986aee7ef80a6ed3cd127814714659cb245ab50b87a27` |
| **`tokenpage#14`** | `scripts/diagnose_real_qwen4_ple.py --mock-selftest` (`3x -I`) | **Bit-exact** `cc8615dc58ed4331745fa3791967c5257847ee3858d7b3727ee33dbed4fe1a85` |
| **`siliqwen#5`** | `tests/test_siliqwen4_cpu.py` (`3x -I`) & `tests/test_siliqwen_v3_cpu.py` | **`5/5 OK`** (`3/3`) & **`4/4 OK`** |
| **`siliqwen#5`** | `tests/test_siliqwen4_torch.py` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) | **`2/2 OK`** |
| **`siliqwen#5`** | `siliqwen/siliqwen4_quant_packer.py --cpu-selftest` (`3x -I`) & `--torch-selftest` | **Bit-exact** `bfdc1d47808a8d57c5d233a68e7bc458e9e31559fe41070b4597d025226fa38b` & `cc6fd4596cbf9daab089cf1c0e24ecc00cf0f67c9d5efd7db07fc5fdbdc007e5` |
| **`siliqwen#5`** | `scripts/run_brev_siliqwen4_build.sh --dry-run` | **`6/6 PASS`** (`$0.00` spend) |
| **`hf_dataset`** | `HfApi().list_repo_tree` + `sha256sum -c SHA256SUMS` + `pyarrow` Parquet check | **`8/8 OK`**, live LFS `fafa18c09584883fd675062c35dde9f95a8476668113e17a73cb67ba9d8c83f6`, `248,320 x 14`, `token_id`/`l2_pure_slot`/`l2_plus_bpe_slot` bijections `True`, `82,758` clusters, `200,630` multi-token |
| **All 3 Targets** | `aletheia audit-check <file> --safety-scan --include-host-hygiene` | **`28/28 PASS`** (`0` secrets, `0` host leaks, `0` internal IDs, `0` bare `assert`s, `PYCACHE=0`, `WEIGHTS=0`) |

---

## 3. Blocking Findings (`P0` / `P1` — All in `Moissanite-Labs/siliqwen#5`)

### `P0-1` — Guaranteed Host RAM OOM in `apply_qwen4_posttrain_kn_torch` Full-PLE Concatenation (`siliqwen#5`)
- **Location:** `siliqwen/siliqwen4_quant_packer.py:371` (`apply_qwen4_posttrain_kn_torch`, invoked at `:860` inside `stream_pack_hf_checkpoint`, invoked by `scripts/run_brev_siliqwen4_build.sh:224-234`).
- **Root Cause:** Unconditionally runs `full_ple = torch.cat([state_dict[sk].to(device="cpu", dtype=torch.float64) for sk in shard_keys], dim=0)`. Real `Qwen4` Layer-1 PLE is `128` shards x `[1,250,028, 128]` = `160,003,584 x 128` elements. Converting all `128` shards to `float64` in the list comprehension allocates `163,843,670,016 B` (`152.59 GiB`), and `torch.cat` allocates a second `152.59 GiB` (`305.18 GiB` peak on top of the `38.15 GiB` BF16 `state_dict`), crashing `g7e.4xlarge` (`128 GiB` host RAM) whether `ple_gl_whiten` is `True` or `False`.
- **Minimal Repro:** Run `python3 -m siliqwen.siliqwen4_quant_packer --pack-hf <Qwen4-35B-A3B@849378c8> --out /tmp/out --sku B2 --device cuda:0` (or `run_brev_siliqwen4_build.sh --execute-cloud --confirm-spend-under-10usd`); host OOM occurs in `apply_qwen4_posttrain_kn_torch` before any tensor is quantized.
- **Required Fix:** Accumulate the `16` per-head `128x128` Grams (`gram_e`) by streaming shard-by-shard in bounded row chunks (`<= 65,536` rows per chunk), compute each `128x128` `M_h`, and transform/cast each shard in-place chunkwise (`<= 64 MiB` peak scratch).

### `P0-2` — Guaranteed Host RAM OOM in `pack_tensor_torch` (`CODEC_D4_SHIFT256_H64`) & Unchunked GPU `float64` Peak (`siliqwen#5`)
- **Location:** `siliqwen/siliqwen4_codecs.py:1739-1741` (`pack_tensor_torch` `CODEC_D4_SHIFT256_H64`, which is `run_brev_siliqwen4_build.sh:19` default `PLE_CODEC="d4_shift256_h64"`) and `siliqwen/siliqwen4_codecs.py:1552,1665-1710` (`CODEC_D4_4D4_H64`).
- **Root Cause:** For a single real PLE shard (`[1,250,028, 128]` = `160,003,584` floats = `40,000,896` 4-vectors), `y @ cb.t()` and `dists = ... - 2.0 * (y @ cb.t()) + cb_sq.unsqueeze(0)` each allocate `[40,000,896, 256]` in `torch.float64` (`81,921,835,008 B = 76.30 GiB` each -> `152.59 GiB` temporary peak per shard on CPU RAM on top of `38.15 GiB` `state_dict`). In addition, `stream_pack_hf_checkpoint:835-872` pins all `~65 GiB` BF16 text-core weights on `cuda:0` (`95 GiB` VRAM) while `pack_tensor_torch` packs `[256, 1536, 2048]` (`6.00 GiB` `float64` + multiple `6.00 GiB` intermediates) unchunked.
- **Minimal Repro:** `pack_tensor_torch(torch.empty((1250028, 128), dtype=torch.bfloat16), CODEC_D4_SHIFT256_H64)` attempts `[40000896, 256]` `float64` allocation (`76.30 GiB` x 2 = `152.59 GiB` > `128 GiB`).
- **Required Fix:** Chunk `pack_tensor_torch` over bounded group batches (e.g., `<= 16,384` groups = `~4.2 MiB` per temp tensor), and stream/release `state_dict` entries as each tensor is packed.

### `P1-1` — Fail-Open `GL(d)^16 -> MXFP8` Protection Invariant in Default Packer & Gate Suite (`siliqwen#5`)
- **Location:** `siliqwen/siliqwen4_quant_packer.py:144,147,477-493,623-647` (`PLEOptConfig` + `select_codec_and_residency` + header gate) and `siliqwen/eval_siliqwen4_gates.py:351` (`run_mock_torch_gate_eval`).
- **Root Cause:** `PLEOptConfig` defaults to `gl_whiten=True, mxfp8_ple_proj=False`. The mandatory `PLE_GL_REQUIRES_MXFP8_PROJ` check exists only inside `PLEOptHeaderV4.__post_init__` (`siliqwen4_ple_tokgroup.py:171-176`), which `pack_state_dict_to_slqw4:623` constructs only when `mxfp8_ple_proj or layout == CENTROID_TOKENPAGE or num_centroids > 0`. Under defaults (exercised by `eval_siliqwen4_gates.py --mock-eval`), `GL(d)^16` whitening runs (`FLAG_PLE_GL_WHITENED` set), `ple.key_proj`/`value_proj` are packed at `CODEC_E8_H64` (`4.125 bpw`) instead of `MXFP8`, no `PLEOptHeaderV4` is emitted, and the gate suite returns `PROMOTE`.
- **Minimal Repro:** `PYTHONPATH=. python3 -I -B siliqwen/eval_siliqwen4_gates.py --mock-eval` -> `overall_pass: true`, `status: PROMOTE` while `PLEOptConfig(gl_whiten=True, mxfp8_ple_proj=False)` routes `ple_overhead_mat` to `CODEC_E8_H64` (`codec_id=2`).
- **Required Fix:** Enforce `if self.gl_whiten: require(self.mxfp8_ple_proj, "PLE_GL_REQUIRES_MXFP8_PROJ", ...)` inside `PLEOptConfig.__post_init__` (or default `mxfp8_ple_proj=True` and enforce fail-closed in `pack_state_dict_to_slqw4` + `eval_siliqwen4_gates.py`).

### `P1-2` — Broken Real-HF Pack -> `SiliQwen4Runtime.from_archive` Load Path (`siliqwen#5`)
- **Location:** `siliqwen/siliqwen4_quant_packer.py:824` (`stream_pack_hf_checkpoint`) and `siliqwen/siliqwen4_runtime.py:1686-1688,1713,2155` (`PLENgramEmbedding`, `SiliQwen4Runtime.from_archive`).
- **Root Cause:** `stream_pack_hf_checkpoint:824` sets `ple_vocab_per_head=10000224 // 16` (`625,014`), double-dividing the `16`-head mean `10,000,224` (`160,003,584 / 16`) by `16`. `PLENgramEmbedding.__init__` computes `total_rows = 16 * 625,014 = 10,000,224` and fails `10,000,224 % 128 == 0` (`PLE_SHARD_DIV`). Even with `10,000,224`, `from_archive:2155` constructs `build_qwen4_text_model(cfg, dtype=torch.float32)` (`76.3 GiB` CPU PLE allocation before `load_state_dict`), and `lookup_cpu:1713` re-`torch.cat`s all `128` shards on every forward pass.
- **Minimal Repro:** `build_qwen4_text_model(Qwen4ArchConfig(ple_vocab_per_head=10000224 // 16, ple_shards=128))` -> `SiliQwen4Error: [PLE_SHARD_DIV] PLE rows must divide by shards`.
- **Required Fix:** Fix `ple_vocab_per_head=10000224`, map lookup indices directly to `(shard_idx, row_in_shard)` without `torch.cat`, and avoid pre-allocating redundant `float32` CPU PLE storage during `from_archive`.

### `P1-3` — Combined `SLQW4PLE` (`159.99 MiB`) + `Q5-D4` (`128K`) Overflows `8 GiB` VRAM by `115.63 MiB` (`siliqwen#5`)
- **Location:** `siliqwen/siliqwen4_ple_tokgroup.py:427,458,466` (`compute_slqw4ple_and_q5_b2_pro_summary`) and `scripts/run_brev_siliqwen4_build.sh:4-5`.
- **Root Cause:** `compute_slqw4ple_and_q5_b2_pro_summary` adds `gpu_addition_bytes = 167,759,744 B` (`159.99 MiB`: `16K` centroids + `256,700` hot `D4` rows + `MXFP8` `ple_proj` delta) ONLY to `vram_64k_slqw4ple` (`:458`) and omits it from `vram_128k_q5_d4` (`:466`), which has only `+44.36 MiB` headroom. Yet `run_brev_siliqwen4_build.sh:4-5` advertises both `SLQW4PLE` (`160 MiB` GPU cache) AND `128K in 8 GiB VRAM` together.
- **Minimal Repro:** `compute_qwen4_8gb_budget("B2", ple_codec_id=7, ple_mxfp8_proj=True, ple_gpu_cache_bytes=156_946_304, qsa_indexer_mode="q5_d4_h64")` returns `vram_total_128k_gib="8.1129"`, `vram_free_128k_mib="-115.63"`, `fits_8gib_128k=False` (actual combined max VRAM context is `110,328` tokens; `128K` fits with `MXFP8` proj `+10.31 MiB` and `<= 34 MiB` hot PLE cache).

---

## 4. Non-Blocking `P2` Findings (`14` Total Across Targets)

1. **`tokenpage#14` / `hf_dataset` (`1.704x` mislabel):** `docs/QWEN4_LINGUISTIC_PLE_TOKENPAGE.md:11` & `hf_dataset/README.md:62` attach `1.704x` to `6,639 pointed rasm -> 4,598 stems` (`1.444x`); `1.704x = 7,836 trimmed forms / 4,598 stems`.
2. **`tokenpage#14` / `hf_dataset` (`139030` vs `139029` floor):** `scripts/build_qwen4_clusters.py:679` & `hf_dataset/data/qwen4_slqw4ple_layout.json:75` list `b2_pro_max_vram_ctx_tokens_q5_d4: 139030` (rounds `139029.92`, `+474 B` over `8 GiB` without `SLQW4PLE` cache; `110,328` with `159.99 MiB` cache).
3. **`tokenpage#14` (`slqw4ple.py` tautological `rt_err` check):** `tokenpage_ple/slqw4ple.py:836-840` compares identical `rec` and `rec2`; `:880,905` return hardcoded `0.0`.
4. **`tokenpage#14` / `siliqwen#5` (ABI `active_head_dim` drift):** `tokenpage_ple/slqw4ple.py:121` allows `(16,32,64,128)` whereas `siliqwen/siliqwen4_ple_tokgroup.py:162` allows `(8,16,32,64,128)`.
5. **`tokenpage#14` / `siliqwen#5` / `hf_dataset` (`diagnose_real_qwen4_ple.py` & `build_qwen4_clusters.py`):** `_resolve_safetensors_target` checks `blobs/<hex64>` name without root anchoring (`:69-87`); plain `json.loads` used in CLI entrypoints (`diagnose_real_qwen4_ple.py:111`, `build_qwen4_clusters.py:799`); `_load_cluster_assignments:402` lacks range/duplicate validation on `token_id`; docs describe `diagnose_real_qwen4_ple.py` as a "streaming GPU diagnostic" while implementation is NumPy CPU.
6. **`hf_dataset` (`LICENSE:190` attribution boilerplate):** `LICENSE:190` appendix states `Copyright 2026 Alibaba Cloud` without listing the dataset's own copyright line (`NOTICE` handles upstream attribution properly).
7. **`siliqwen#5` (`pack_tensor_torch` / `fix_a_sum_torch` vs pure-Python parity):** `siliqwen4_codecs.py:1463` claims exact bit-parity while scale-search multipliers differ (`1609,1675,1772` vs `1245,1316,1372`) and `fix_a_sum_torch` (`siliqwen4_runtime.py:421`) uses raw `frexp` vs `ceil_pow2`.
8. **`siliqwen#5` (`run_brev_siliqwen4_build.sh`):** `--enable-sililoop` (`:43,77`) updates plan output only (never forwarded to packer); Stage 5 `for slqw_f in "${RELEASE_DIR}"/*/*.slqw` (`:244`) silently `continue`s on empty match without count check if `brev copy` nests `out_bundle/`.
9. **`siliqwen#5` (`SafeTensorsPreReader` bounds):** `siliqwen4_codecs.py:561-581` checks `0 <= offs[0] <= offs[1] <= payload_limit` but not `(offs[1]-offs[0]) == prod(shape)*itemsize` or non-overlap.
10. **`siliqwen#5` (`PLEOptHeaderV4` framing placeholders):** `siliqwen4_quant_packer.py:642-645` passes `num_descriptors=cfg.vocab_size`, `payload_crc32=0`, `payload_sha256=b"\x00"*32`; `PLEOptHeaderV4.verify_manifest_dict` (`:294-304`) checks `mode`, `active_head_dim`, `indirection_flags`, and `header_sha256` only (outer `.slqw` container verifies full payload CRC/SHA).
11. **`siliqwen#5` (stale comment):** `siliqwen4_codecs.py:727,739` comment says `8L core = 10,461,184 params`, whereas the actual sum is `10,866,688` (`under_60mb` gate still passes).

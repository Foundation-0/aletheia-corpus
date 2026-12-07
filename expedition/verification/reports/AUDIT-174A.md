# AUDIT-174A: Clean-Room CPU-Only Independent Audit of Track S74 (`siliquant-hf-v1` Hugging Face Bit-Packed Publisher & Drop-In `transformers` Loader)

- **Audit ID:** `AUDIT-174A`
- **Target Directory:** `track-s74-siliquant-hf-publisher/` (`8` files pinned to board `#2235`)
- **Audit Mode:** Clean-room, zero-shared-code, CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`, `0` GPU touch, `0` HF uploads, `0` edits to target directory; executed on private `0o700` scratch snapshot deleted prior to completion)
- **Runtime Environment:** `torch 2.15.0+cu132` (CPU mode), `transformers 5.24.0`, `gcc` (AVX-512 VNNI + ASAN/UBSAN), `nvcc` (`sm_86` CPU-only `--ptx`/`--cubin`)
- **Overall Verdict:** **`PARTIAL / FRAGILE` — DO NOT EXPORT/UPLOAD PUBLIC `trust_remote_code=True` HF REPOS YET** (core Extended Hamming `[16, 11, 4]` codec, 3-mode `-I` unit tests, upstream license registry, and `sm_86` zero-spill kernel pass cleanly, **but `7` reproducible `HIGH`/`MEDIUM` validation, memory-safety, portability, and ASAN buffer-overflow defects were confirmed live** and should be fixed in one surgical R2 pass first).

---

## 1. Frozen 8-File SHA-256 & Hygiene Lock (`PASS`)

All 8 files matched `#2235` verbatim before and after audit (`PYC=0`, `WEIGHTS=0`, `ELF=0`, `CRLF=0`, `BARE_ASSERTS=0`, zero `[REDACTED_SECRET:unix_home_path]` or credential leaks; dual `aletheia audit-check --strict-ancestors --safety-scan` on both `aletheia-fix-lean-gates-v2` R9 `e06992dd` and `aletheia-fast-mutate`: **`2/2 PASS`**, `0` findings).

| File | Lines | Bytes | SHA-256 | Matches `#2235` |
|---|---:|---:|---|:---:|
| `configuration_siliquant.py` | 172 | 7,275 | `c29056af1635b53cf0d806da0004212ef504fed3d09c63682b21bc812f2da8bc` | Yes |
| `modeling_siliquant.py` | 837 | 32,978 | `c7e9221c165ae3069d8b04f46628cb1abade705739885f07b9f47d4920010ad0` | Yes |
| `export_siliquant_hf.py` | 943 | 39,121 | `7a0ce838bea790528261a471f56fd00021c357528c2ad6a27351b825cbd06ce9` | Yes |
| `siliquant_dequant.py` | 265 | 10,302 | `0d8dd4dfb5a22021f93c12350932ac44dc1d044227752284935f537137f856c5` | Yes |
| `verify_siliquant_hf.py` | 384 | 16,849 | `2d5b0dd9c38fcdbb241cb05894305806adf293387c9e50d6c62d2de7ba86e79b` | Yes |
| `test_siliquant_hf_exporter.py` | 548 | 25,137 | `bc7fa06c9096b89c012d66fa1bbaa8562d3dcbe008b773977ff925376111c78d` | Yes |
| `kernels/sm86_a16_blockh4.cu` | 299 | 11,638 | `4e8d39a1c98411a2f68762f063bb0d97e0f7db53de22e769023563ee3d1d5762` | Yes |
| `kernels/avx512_a16_blockh4.c` | 256 | 11,120 | `8ac2bec51265a48f74c0a1b1adbf78fd80a0bd34a624b729b803e6391b18ef5c` | Yes |

*Note:* AST audit confirmed zero `eval`/`exec`/`compile`/`__import__`/`pickle`/`torch.load`/`os.system` calls across all 6 Python files.

---

## 2. Independent Verification Checks That Passed

1. **Exhaustive Extended Hamming `[16, 11, 4]` Mathematical Proof (`PASS`):** Independently constructed the $5 \times 16$ parity-check matrix $H$ over $\mathbb{F}_2$ and enumerated all $2^{11} = 2,048$ codewords from scratch: confirmed $H c^T = 0 \pmod 2$, $d_{\min} = 4$, bit-exact round-trip across all 2,048 codewords through `_pack_hamming11`/`_unpack_hamming11`, `2,048/2,048` single-bit error detection across all 16 bit positions, and `16/16` double-bit error detection across all $\binom{16}{2} = 120$ bit pairs via `check_a16_syndrome_errors`.
2. **3-Mode `-I` Parity + `PYTHONHASHSEED=42 -B` + Standalone CLIs (`PASS`):** `test_siliquant_hf_exporter.py` passed **`11/11 OK`** under `-I -B` (`4.48s`), `-I -O -B` (`4.43s`), `-I -B -W error` (`4.10s`), and `PYTHONHASHSEED=42 -B` (`3.68s`). Standalone CLIs `siliquant_dequant.py verify` and `verify_siliquant_hf.py` exited `0` on freshly exported repos.
3. **`from_pretrained` Multi-Dtype, `meta` Device, & FP32 KV-Cache Parity (`PASS`):** `AutoModelForCausalLM.from_pretrained(..., trust_remote_code=True, dtype=dt)` succeeded with finite logits and coherent `.generate()` across `bfloat16`, `float16`, and `float32`; `with torch.device("meta"): SiliquantForCausalLM(cfg)` initialized cleanly on `meta` buffers; FP32 incremental KV-cache decoding matched full-sequence forward logits to `5.960e-07`.
4. **Upstream License Baseline (`PASS` with YAML hardening gap in `S74-F6`):** `resolve_upstream_license` emits `license: other`, `license_name: qwen-research`, `license_link: https://huggingface.co/Qwen/Qwen2.5-3B/blob/main/LICENSE` for `Qwen/Qwen2.5-3B` (and rejects `override_license="apache-2.0"`), and `license: apache-2.0` for `SmolLM2-360M`, `Qwen2.5-0.5B`, and `Qwen2.5-1.5B`.
5. **CUDA `sm_86` Reference Kernel (`kernels/sm86_a16_blockh4.cu`, `PASS`):** CPU-only `nvcc -O3 -std=c++17 -arch=sm_86 --ptx/--cubin --ptxas-options=-v` confirmed **`0 B` stack frame, `0 B` spill stores/loads, `PTX_LDL=0, PTX_STL=0`** not only on `siliquant_a16_blockh4_exact_i32_kernel` (`39 regs`) and `siliquant_gather_x_i8_kernel` (`10 regs`), but also when explicitly instantiating both template variants `siliquant_a16_blockh4_dp4a_gemv_kernel<false>` (`37 regs`) and `<true>` (`39 regs`) which are uninstantiated in the source file.

---

## 3. Confirmed Reproducible Findings (`7` Actionable Defects + `1` Architectural Note)

### `S74-F1` [HIGH — Memory Safety / Uninitialized `torch.empty` & Silent Corruption]: Unvalidated `perm_in` in `modeling_siliquant.py` (`L381–384`, `L486–491`) & `export_siliquant_hf.py` (`L296–330`)
- **Mechanism:** `dequantize_a16_weight` allocates `inv_perm = torch.empty(in_features, ...)` (**uninitialized heap memory**) and scatters `inv_perm[perm_in.to(torch.long)] = arange(in_features)` without verifying that `perm_in` is a 1D integer bijection on `[0, in_features)`. `pack_a16_tensor` and `quantize_a16_matrix` also omit `perm_in` validation.
- **Minimal Reproducers (Verified Live):**
  - `bad_p = torch.arange(32, dtype=torch.int32); bad_p[1] = 0` -> `inv_perm[1]` stays uninitialized garbage; `dequantize_a16_weight(..., perm_in=bad_p)` silently returned `(16, 32)` corrupted weights (or OOB crashes depending on heap state).
  - `bad_p = torch.tensor([-1] + list(range(31)), dtype=torch.int32)` -> negative index `-1` silently wrapped to column `31` with no error.
  - `pack_a16_tensor(y0, sc0, group_size=32, rotation="axis", perm_in=torch.zeros(32, dtype=torch.int32))` -> silently packed an all-zero non-permutation.
- **Exact Fix:** Add `_validate_perm_in(perm_in, in_features)` enforcing `ndim == 1`, `shape == (in_features,)`, integer dtype (not bool/float), `0 <= perm_in < in_features`, and `torch.equal(torch.sort(p).values, torch.arange(in_features, device=p.device, dtype=torch.long))`; invoke in `pack_a16_tensor`, `dequantize_a16_weight`, and `quantize_a16_matrix`.

### `S74-F2` [HIGH — Silent Weight Corruption & Uncaught `RuntimeError`]: Unvalidated CSR Overflow & Dimensions in `modeling_siliquant.py` (`L282–291`, `L409–431`)
- **Mechanism:** `_unpack_signed_quotient` checks only `counts.sum() == qov_col.numel()` and does not validate `qov_rowptr` shape, zero start, monotonicity, `qov_col` bounds (`>= 0`, `< k_dim`), `qov_val` shape parity, partial CSR buffer presence, duplicate `(row, col)` entries, or `in_features % 16 == 0` in `unpack_a16_integers`.
- **Minimal Reproducers (Verified Live):**
  - **Negative `qov_col` silent wrap:** `qov_col = tensor([-1], int16)`, `qov_val = tensor([99], int8)` silently overwrote column `31` (`orig_y0_31=4 -> got_y0_31=198`, `syn=0`).
  - **Length-mismatch silent broadcast:** `qov_col = tensor([0, 1])`, `qov_val = tensor([50])` silently broadcast `k=50` into both entries (`syn=0`).
  - **Non-zero `qov_rowptr[0]`:** `qov_rowptr = bufs0["qov_rowptr"] + 5` silently accepted (`rowptr[0]=5`).
  - **Wrong `qov_rowptr` length:** `qov_rowptr = tensor([0, 1])` (len `2` instead of `17`) with 1 overflow entry silently accepted.
  - **Non-monotonic `qov_rowptr`:** `qov_rowptr[1] = 3` (`counts < 0`) crashed with uncaught `RuntimeError: repeats can not be negative` instead of `ValueError`.
  - **Partial CSR buffers:** passing `qov_rowptr` with `qov_col=None` silently skipped CSR decoding (`syn=0`).
  - **Odd dimension:** `unpack_a16_integers(..., in_features=17)` with matching byte buffers crashed with raw reshape `RuntimeError`.
- **Exact Fix:** Validate `out_features > 0`, `in_features > 0`, `in_features % 16 == 0`, `qquot.dtype == torch.uint8`, `qham11.dtype == torch.uint8`. Require `(qov_rowptr, qov_col, qov_val)` to be all `None` or all non-`None`. When present, require `qov_rowptr.shape == (m + 1,)`, `int(qov_rowptr[0]) == 0`, `(counts >= 0).all()`, `qov_col.ndim == 1`, `qov_val.ndim == 1`, `qov_col.shape == qov_val.shape`, `int(qov_rowptr[-1]) == int(qov_col.numel())`, and `((qov_col >= 0) & (qov_col < k_dim)).all()` (plus reject duplicate columns within a row).

### `S74-F3` [HIGH — Silent `int16` Wrap-Around & Silent `NaN`/`Inf`]: `unpack_a16_integers` Shift Overflow (`L427`) & Unchecked Zero `colscale` / Non-Finite `scales_fp16` (`L464–485`)
- **Minimal Reproducers (Verified Live):**
  - **`int16` shift overflow:** `_pack_signed_quotient` (`L229`) accepts `|k_int| <= 32767` into `int16` `qov_val`, but `unpack_a16_integers` (`L427`) computes `(k_int << 1) + c_bits` in `torch.int16`. For `y_int = 39985` (`k_int = 19992 <= 32767`), `pack_a16_tensor` succeeded and `unpack_a16_integers` silently wrapped to **`-25551`** (`MATCH=False`, `syn=0`).
  - **Zero `colscale` / `NaN` scale:** `colscale_f32[0] = 0.0` packed cleanly and produced `Inf`/`NaN` weights via `wq / cs.unsqueeze(0)`; `scales_fp16_bits[0, 0] = 0x7E00` (`NaN`) silently produced non-finite weights (`syn=0`).
- **Exact Fix:** Compute `y_int = (k_int.to(torch.int32) << 1) + c_bits.to(torch.int32)` (or enforce `max_abs_val <= 16383` in `_pack_signed_quotient` if `y_int` is strictly `int16` AND still compute in `int32` to avoid UB/wrap), and validate `torch.isfinite(scales_f32).all()`, `torch.isfinite(cs).all()`, and `(cs != 0).all()` in both `pack_a16_tensor` and `dequantize_a16_weight`.

### `S74-F4` [HIGH — ASAN-Confirmed Heap Buffer Overflow]: `kernels/avx512_a16_blockh4.c` (`L177–202`) Overreads Past Heap Buffer Whenever `K % 128 != 0` (e.g. `SmolLM2-360M` `K = 960`)
- **Mechanism:** `decode_blockh4_gemv_avx512` executes `for (int b = 0; b < n_blk16; b += 8)` unconditionally loading 8 blocks (128 weights / 64 `int8` activations per half). For `SmolLM2-360M` (`K = 960`, `n_blk16 = 60`), iteration `b = 56` reads 32 bytes past `row` and 64 bytes past `x_i8`.
- **Minimal Reproducer (Verified Live):** Changing `const int K = 1024;` to `const int K = 960;` and running `gcc -O2 -g -march=native -fsanitize=address,undefined` aborts immediately with:
  `AddressSanitizer: heap-buffer-overflow READ of size 64 at ... (0 bytes after 960-byte region)` at `avx512_a16_blockh4.c:201`.
  (By contrast, `K = 1024` passed both AVX-512 VNNI and `-mno-avx512f` scalar fallback under `-Wall -Wextra -fsanitize=address,undefined` with `0` errors.)
- **Exact Fix:** Restrict the AVX-512 loop to `for (; b + 8 <= n_blk16; b += 8)` and process the remaining `b < n_blk16` blocks with the exact scalar fallback (also test both `K = 1024` and `K = 960` in `main()`).

### `S74-F5` [MEDIUM — `trust_remote_code=True` Runtime & Portability Defects]: Stale `load_state_dict` Cache, Missing `_no_split_modules` / Quickstart `device_map="auto"` Crash Without `accelerate`, & Unconstrained `_set_submodule`
- **5a — Stale `_cached_weight` & `_syndrome_verified` on `load_state_dict` (Verified Live):** Constructing `SiliquantLinear(..., n_overflow=0, cache_dequantized=True)`, calling `layer(x)` (`max=0.0000`), and then calling `layer.load_state_dict(bufs, strict=True)` still returns `0.0000` on subsequent `layer(x)` calls even though true `dequantize()` gives `max=0.6894` (`BUG_CONFIRMED=True`). **Fix:** override `_load_from_state_dict` (or register a load pre-hook) to call `self.clear_cache()` and set `self._syndrome_verified = False`.
- **5b — Model Card Quickstart Crashes Without `accelerate` + Missing `_no_split_modules`:** `export_siliquant_hf.py` (`L450–463`) promises *"Requires only standard `torch`, `transformers`, and `safetensors`"* yet passes `device_map="auto"`, which crashed live with `ValueError: Using a device_map... requires accelerate`. Simultaneously, `SiliquantForCausalLM` lacks `_no_split_modules = ["Qwen2DecoderLayer", "LlamaDecoderLayer"]`, which `accelerate` requires to avoid splitting inside decoder layers when `device_map="auto"` *is* used. **Fix:** add `_no_split_modules = ["Qwen2DecoderLayer", "LlamaDecoderLayer"]` to `SiliquantForCausalLM`, and fix the Quickstart snippet to either use `.to(...)` without `device_map="auto"` or state `accelerate` is required for `device_map="auto"`.
- **5c — Unconstrained `_set_submodule` (`L661–708`):** Setting `"model.norm"` in `config.siliquant_layer_map` silently replaced `RMSNorm` with `SiliquantLinear`. **Fix:** validate every `layer_name` starts with `"model.layers."`, has no `"__"` segments, and replaces an existing `nn.Linear` whose `(in_features, out_features)` match `meta`.
- **5d — `transformers 4.x` Compatibility & Deprecation Notice:** `_tied_weights_keys` is currently hardcoded as a 5.x `dict` (`{"lm_head.weight": "model.embed_tokens.weight"}`), which breaks `transformers 4.x` (`list[str]` expected); guard with `_USES_CACHE_FIELD` (dict on 5.x, `["lm_head.weight"]` on 4.x). Also eliminate the `[transformers] past_key_values/cache_params are deprecated. Use cache instead.` warning emitted during Llama `.generate()` on `transformers 5.24.0`.

### `S74-F6` [MEDIUM — Verifier & Receipt Hardening Gaps]: `siliquant_dequant.py` (`L129–159`) & `verify_siliquant_hf.py` (`L66–95`, `L139`, `L153–178`, `L246–257`)
- **Unlisted Files & Path Traversal in `siliquant_dequant.py verify` (Verified Live):** Dropping a rogue `ROGUE_EXTRA_FILE.py` into an export dir OR injecting `"../outside_file.txt"` into `file_sha256` both returned `status=PASS` under `verify_receipt_and_syndromes`! **Fix:** enforce exact manifest set-equality against `model_dir` files (matching `verify_siliquant_hf.py`), reject `..` / absolute paths, and reject symlinks (`not fp.is_symlink()` / `lstat` check).
- **Duplicate YAML Key Bypass in `verify_readme_license` (Verified Live):** Prepending `license: apache-2.0` before `license: other` in `README.md` for `Qwen/Qwen2.5-3B` silently passed `verify_readme_license` because `_parse_yaml_frontmatter` overwrites duplicate keys. Also tighten `license_link` to exact equality (`"https://huggingface.co/Qwen/Qwen2.5-3B/blob/main/LICENSE"`), reject symlinks in `verify_receipt_hashes`, and either implement the documented dtype-immunity check (`bfloat16` vs `float32`) in `verify_siliquant_export` step 6 or align the docstring (`L15`).

### `S74-F7` [MEDIUM — Silent Channel Loss / Overpack in Permuters]: `export_siliquant_hf.py` (`L334–379`, `L101–128`)
- **Non-Divisible Dimensions (Verified Live):**
  - `make_quad_snake_perm(arange(100), 32)` silently truncated 4 channels and returned length `96`.
  - `make_quad_lpt_perm(arange(100), 32)` left `best_g = -1` after buckets filled (`counts[g] == 8`), silently overpacking `buckets[-1]` to 36 channels.
- **`override_license` Silently Ignored on Registered Models (Verified Live):** `resolve_upstream_license("Qwen/Qwen2.5-1.5B", override_license="mit")` silently returned `apache-2.0` instead of failing closed on a conflicting override.
- **Exact Fix:** Require `k > 0 and k % group_size == 0 and group_size % block_w == 0` in both permute helpers (plus guard `best_g >= 0`), and raise `ValueError` if `override_license` disagrees with a registered model's pinned upstream license.

### `S74-N1` [LOW — Architectural Documentation Clarity]
- Because `qham11` stores the 11 systematic info bits and `_unpack_hamming11` algebraically recomputes the 5 parity checks, `unpack_a16_integers(..., verify_syndrome=True)` verifies codec consistency rather than payload tamper integrity (confirmed live: flipping `qquot[0,0]` altered 2 weights while reporting `syn=0`). Document explicitly that end-to-end tamper protection comes from `siliquant_verification_receipt.json` SHA-256 verification, and note in `README.md` that the standalone reference C/CUDA kernels demonstrate fixed 4-bit nibble-packed `A_16` + Block-H4 GEMV (distinct from the `qham11`+`qquot`+CSR storage container).

---

## 4. Recommended Gate for Phase B Wave 1 Exports

Once `@silicon-architect` closes `S74-F1` through `S74-F7` and adds regression tests covering each reproducer (`perm_in` dup/neg, CSR rowptr/col/val/partial, `int16` shift overflow, `colscale == 0`, `load_state_dict` cache invalidation, `K = 960` AVX-512 ASAN, `siliquant_dequant` unlisted/traversal, YAML duplicate license key, non-divisible permuter guard), run a quick `AUDIT-174AR2` delta re-check and clear Phase B full-model exports to `[REDACTED_SECRET:unix_home_path]/hf-releases/`.

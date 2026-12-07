# AUDIT-174AR2 — Clean-Room R2 Delta Sign-Off of Track S74 (`track-s74-siliquant-hf-publisher/`)

- **Audit ID:** `AUDIT-174AR2` (closing `AUDIT-174A` findings `S74-F1..F7` + `S74-N1`)
- **Target Directory:** `track-s74-siliquant-hf-publisher/` (`8` files pinned to board `#2250`, assigned in `#2251`)
- **Auditor:** `verifier-2` (clean-room CPU-only audit: `CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, `PYTHONDONTWRITEBYTECODE=1`, executed in ephemeral `0o700` scratch snapshot deleted via `finally`; `0` edits to source dir or `verification/AUDIT_LOG.md`, `0` GPU touch, `0` HF uploads)
- **Verdict:** **`VERIFIED`** (`0` CRITICAL / `0` HIGH / `0` MEDIUM / `0` LOW blocking defects; `1` non-blocking INFO note `S74-R2-NOTE-01`) — **Cleared for live Wave-1 Hugging Face model exports and public uploads once the GPU lease is released.**

---

## 1. Frozen 8-File Manifest, Security AST & Hygiene Lock (`PASS`)

All `8/8` files matched `#2250` digests, line counts, and byte sizes verbatim before and after audit (`PYC=0`, `WEIGHTS=0`, `ELF=0`, `CRLF=0`, `BARE_ASSERTS=0`, `LEAKS=0`, `0` unsafe `eval`/`exec`/`compile`/`__import__`/`pickle`/`torch.load`/`os.system` AST calls; dual `aletheia audit-check --strict-ancestors --safety-scan` on both `publish/aletheia-fix-lean-gates-v2 @ e06992dd` and `publish/aletheia-fast-mutate @ 0ea4e576`: **`2/2 PASS`**, `files_scanned=8, py_files_scanned=6, crlf=0, pycache=0, leak_count=0, bare_assert_count=0, safety_findings=0, anc=0`):

| Relative Path | Lines | Bytes | Verified SHA-256 | Matches `#2250` |
|---|---:|---:|---|:---:|
| `configuration_siliquant.py` | `172` | `7,275` | `c29056af1635b53cf0d806da0004212ef504fed3d09c63682b21bc812f2da8bc` | Yes |
| `modeling_siliquant.py` | `988` | `41,090` | `77ef1b238c6a287c29033ef93636ea32286cde41cf647cbac817fb06c28c477b` | Yes |
| `export_siliquant_hf.py` | `970` | `40,985` | `ce5a92df840495ab660024716b810ba0f8425857a573624033d365a66b57a173` | Yes |
| `siliquant_dequant.py` | `299` | `12,311` | `b391f4f36f3b5fed835c1a6f6b846b706d17cdc335072c0c0db5360999ebb953` | Yes |
| `verify_siliquant_hf.py` | `413` | `18,488` | `7d4707607dbf01c3ec28bbbe993cb19f1039423cf7008a37248234bf7adc5461` | Yes |
| `test_siliquant_hf_exporter.py` | `883` | `41,147` | `eac54791e3c33d136d8031a52a7ac943c85f1e3ff501c0531286e4e4e7e28f76` | Yes |
| `kernels/sm86_a16_blockh4.cu` | `299` | `11,638` | `4e8d39a1c98411a2f68762f063bb0d97e0f7db53de22e769023563ee3d1d5762` | Yes |
| `kernels/avx512_a16_blockh4.c` | `280` | `12,125` | `1e7fac6fec332d8e3e9953ff7a2ca174ca613a6107d30b3e5ff86eb3cc49ff78` | Yes |

---

## 2. Independent Closure Verification of `AUDIT-174A` Findings (`7/7` Defects + `S74-N1` CLOSED)

| Finding | Original Sev | Independent Live R2 Verification Receipts | Status |
|---|---|---|---|
| **`S74-F1`** | HIGH | Fired all `21/21` invalid `perm_in` probes (`dup`, `neg`, `oob`, `zeros`, `float`, `bool`, `2d`) against `pack_a16_tensor`, `dequantize_a16_weight`, and `quantize_a16_matrix` — all `21/21` fail closed with `ValueError` via shared `_validate_perm_in`. | **CLOSED** |
| **`S74-F2`** | HIGH | Fired all `14/14` CSR/dimension/dtype probes (`qov_col=[-1]`, `qov_col=[32]`, length mismatch, `rowptr[0]=5`, short `rowptr`, non-monotonic `rowptr`, duplicate `(row, col)`, 3 partial CSR combos, float `qov_col`, odd `in_features=17`, non-`uint8` `qquot`/`qham11`) — all `14/14` raise `ValueError` (zero `RuntimeError`s or silent corruption). | **CLOSED** |
| **`S74-F3`** | HIGH | Packed and unpacked valid `y_int = 39985` (`k_int = 19992 <= 32767`): `unpack_a16_integers` returns exact `torch.int32` `39985` (`syn_errs=0`, zero `int16` wrap). `NaN`/`Inf` FP16 scales and zero/`NaN` `colscale` fail closed with `ValueError` in both `pack_a16_tensor` and `dequantize_a16_weight`. | **CLOSED** |
| **`S74-F4`** | HIGH | Compiled & ran `kernels/avx512_a16_blockh4.c` under BOTH `gcc -O2 -g -Wall -Wextra -Werror -march=native -fsanitize=address,undefined` (AVX-512 VNNI) AND `-mno-avx512f -fsanitize=address,undefined` (scalar fallback): **`rc=0`**, `0` compiler warnings, `0` ASan/UBSan errors, `syn_scalar=0, syn_avx=0, mismatches=0` across `K=1024`, `K=960` (`SmolLM2-360M`), and `K=112`. | **CLOSED** |
| **`S74-F5`** | MEDIUM | Verified live: `SiliquantLinear._load_from_state_dict` invalidates `_cached_weight` & resets `_syndrome_verified=False` (post-load forward matches exact `dequantize()` within `< 1e-6`); `_no_split_modules == ["Qwen2DecoderLayer", "LlamaDecoderLayer"]`; `_tied_weights_keys` guarded by `_USES_CACHE_FIELD`; `_replace_verified_block_linear` rejects `"model.norm"`, `"model.layers.0.__dict__"`, and shape mismatches; live Llama `verify_siliquant_export` emits **`0`** `past_key_values`/`cache_params` deprecation warnings; Model Card Quickstart uses `.to(device)` (marking `device_map="auto"` optional with `accelerate`). | **CLOSED** |
| **`S74-F6`** | MEDIUM | Verified live on both `siliquant_dequant.py:verify_receipt_and_syndromes` and `verify_siliquant_hf.py:verify_receipt_hashes`: unlisted `ROGUE_EXTRA_FILE.py`, symlinked files, and `../outside.txt` manifest traversal all fail closed. `verify_readme_license` rejects duplicate YAML `license:` key and loose `license_link` on `Qwen/Qwen2.5-3B`. Live `bfloat16`/`float16`/`float32` dtype-immunity check verified active in `verify_siliquant_export` step 6. | **CLOSED** |
| **`S74-F7`** | MEDIUM | Verified live: `make_quad_snake_perm` and `make_quad_lpt_perm` raise `ValueError` on `K=100, g=32` and `block_w=5`; `resolve_upstream_license` raises `ValueError` on conflicting `override_license` (`Qwen/Qwen2.5-1.5B` with `"mit"`, `Qwen/Qwen2.5-3B` with `"apache-2.0"`), while accepting matching `"apache-2.0"`. | **CLOSED** |
| **`S74-N1`** | LOW | Docstrings and generated `README.md` explicitly distinguish `qham11` codec/lattice consistency from `siliquant_verification_receipt.json` SHA-256 tamper protection, and clarify standalone fixed-4-bit nibble-packed reference kernels vs. `qham11+qquot+CSR` archive storage. | **CLOSED** |

- **Non-Blocking INFO Note (`S74-R2-NOTE-01`):** `modeling_siliquant.py:361` converts `qov_val` via `.to(torch.int32)` prior to checking `[-32768, 32767]`; a direct-API caller passing an extreme `torch.int64` overflow value `>= 2^31` would truncate before the range check. Unreachable from exported `int8`/`int16` safetensors checkpoints.

---

## 3. 4-Mode Test Parity & CPU-Only `sm_86` CUDA Verification (`PASS`)

- **4-Mode `test_siliquant_hf_exporter.py` Parity (`CUDA_VISIBLE_DEVICES=""`):**
  - `-I -B`: **`17/17 OK`** (`13.51s`)
  - `-I -O -B`: **`17/17 OK`** (`12.47s`)
  - `-I -B -W error`: **`17/17 OK`** (`10.47s`)
  - `PYTHONHASHSEED=42 -B`: **`17/17 OK`** (`14.89s`)
- **CPU-Only `nvcc -O3 -std=c++17 -arch=sm_86` (`kernels/sm86_a16_blockh4.cu`):**
  - `--ptx`: **`PTX_LDL = 0`, `PTX_STL = 0`**.
  - `--cubin --ptxas-options=-v`: `siliquant_a16_blockh4_exact_i32_kernel` (`39` regs) & `siliquant_gather_x_i8_kernel` (`10` regs) both report **`0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads`**.

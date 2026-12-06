# `sili-vertical` EKA-1 (`A3-MLA + LatentMoE + Mamba-2`) Local Stage Receipt

- **Date:** `2026-12-05`
- **Repository:** `Moissanite-Labs/sili-vertical` (`repos/sili-vertical`)
- **Base Branch (`untouched`):** `main @ 6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d`
- **Staged Local Feature Branch:** `feat/eka1-a3-mla @ 98e3db8c1d856e369c3d09d044de9f54bf8c86fa` (`NOT_PUSHED`, `dirty=0`)
- **Upstream Model Pinned:** `soketlabs/EKA-1` (`Apache-2.0`, `26.3B`, SHA `f563592e4ddbbdb1ec87258392860a3d52348caf`)
- **Source Audit Input:** `verification/reports/AUDIT_EKA1_ADAPTER_R2_DEC05.md` (`PASS`, `0 P0 | 0 P1`) + `scratch/eka1_adapter/` (read-only, untouched)
- **Spend:** `$0.00` (local CPU/CUDA compile & verification only; `0` live HF Jobs submitted, `0` weights downloaded)

---

## 1. Atomic Diff Summary (`15` files changed, `+5,397 / -91`)

| File | Summary |
| --- | --- |
| `csrc/sili_vertical.h` | Atomic `.slqw v5` ABI bump: `SV_FAMILY_EKA1_MLA_LATENT_MOE = 10U` (`SV_FAMILY_MAX 9U -> 10U`), `SV_ATTN_MASK_MLA = (1U << 5)` (`SV_ATTN_MASK_VALID 0x1FU -> 0x3FU`). |
| `csrc/slqw_mmap.c` | Fail-closed MLA compressed-KV header check on `family_id == 10` or `(attn_mask & 0x20) != 0`: enforces `(attn_mask & 0x25U) == 0x25U` (`GLOBAL \| K_EQ_V \| MLA`) and `global_head_dim > 0U`. |
| `csrc/test_sili_vertical.c` | Added `build_temp_slqw5_ext(...)`, positive EKA-1 `.slqw v5` open (`family_id=10`, `attn_mask=0x25`, `ssm_kind=2`, `ffn_act=1`, `n_global=6`, `n_ssm=23`, `global_head_dim=320`), and negative controls (`family_id=11`, `attn_mask=0x40`, MLA `0x21`, MLA `global_head_dim=0`). |
| `csrc/quant_kernels.c` | Synced Lean theorem count comment (`17/17 -> 18/18 [] axioms`). |
| `lean/CausalEndocrineGate.lean` | Added Pure-`Init` Theorem 18 `eka1_v5_routing_and_64k_vram_witnesses` (`rfl` + `nat_lt_of_add_eq`, `0` forbidden tactics, `0` floats) certifying `10 / 0x3F / 0x25`, `6 * 1 * 320 = 1920`, `1080` vs `3840 B/tok`, `NVFP4 + 448 MiB = 8,137,026,432 < 8,267,812,044` (`7.7 GiB`), `BF16 + 448 MiB = 8,317,905,792` (`> 7.7 GiB`, `< 8.0 GiB`), and host RAM `1,246,502,912 < 26 GiB`. |
| `lean/VerifyAxioms.lean` | Added `#print axioms CausalEndocrineGate.eka1_v5_routing_and_64k_vram_witnesses` (`18/18` literal `[]`). |
| `src/sili_vertical/codecs_ref.py` | Bumped `FAMILY_IDS["eka1_mla_latent_moe"] = 10`, `ATTN_MASK_MLA = 1 << 5`, `ATTN_MASK_VALID = 0x3F`; added `require_exact_bool`, fail-closed MLA header checks (`0x25`, `global_head_dim > 0`), and `D4_SHIFT256_H64` finiteness/LUT-length checks. |
| `src/sili_vertical/eka1_adapter.py` | New clean-room module (`3,403` lines, `0` internal IDs/host paths) delegating reference codecs to `codecs_ref.py`, adding `build_canonical_eka1_header_map` (`9,910` tensors verified bit-for-bit against upstream header), truthful `BF16 -> FP32_RAW` router upcast receipt, exact `Fraction` 64K VRAM oracle, and closing all 10 non-blocking R2 P2 hardening items. |
| `src/sili_vertical/v5_hf_packer.py` | Added `silieka1_26b_v2` (`PHASE1_EXTENSION`, `11` specs / `10` family IDs / `9` lineages, `FULL11_BUDGET_CAP_USD = 2173/50` while preserving `CORE8F = 2999/100` & `FULL10 = 3961/100`), `params_fp32_raw` exact byte parity (`7,667,264,384 B` VRAM, `1,246,502,912 B` host RAM, `1,080 B/tok`, `77/20` USD), EKA-1 codec dispatch (`9,504/9,504` parity), `mla_ext`/`latent_moe_ext`/`mamba2_ext` emission, standalone-mode parity, and LoRA guard for `output_layer.weight`/`word_embeddings.weight`. |
| `src/sili_vertical/slqw4_native_runtime.py` | Updated `Slqw5ArchiveLoader` to fail closed on `mla_ext` stride/mask contract mismatch and expose `mla_ext`, `latent_moe_ext`, `mamba2_ext`, and `header_contract` in `routing_descriptor()`. |
| `src/sili_vertical/center2_runtime.py` | Synced Lean theorem count comments (`17/17 -> 18/18 []`). |
| `src/sili_vertical/__init__.py` | Exported `eka1_adapter` in `__all__`. |
| `tests/test_eka1_adapter.py` | New deterministic CPU/C11 suite (`1,512` lines, `0` bare asserts, `22/22` fail-closed negative controls, optional `--upstream-meta-dir` & `--verify-c11`). |
| `tests/test_sili_vertical.py` | Updated v5 loop across all `11` specs, `0x40`/`family_id=11`/MLA `0x21`/`global_head_dim=0` negative controls, `FULL11` cost assertions, and mocked EKA-1 `run_live_pack` -> C11 `Slqw5ArchiveLoader` roundtrip. |
| `README.md` | Updated concisely in Raz's voice (`11` specs / `10` family IDs / `9` lineages, `18/18 []` Lean, `eka1_adapter.py`, `tests/test_eka1_adapter.py`, `0` internal IDs, `0` host paths). |

---

## 2. Verification Matrix (All Gates PASS)

### A. Lean `4.36.0` (Pure-`Init`, Zero External Dependencies)
- **`3x` clean rebuild (`rm -rf lean/.lake && lake build`):** `3/3 RC=0`, `0` warnings, bit-exact `.olean` SHA-256:
  `dcd309ab6e0723956871fd19b46b50c8224fa329c738986df24f93cd6eefe800`
- **`lake env lean VerifyAxioms.lean`:** **`18/18` literal `[]`** (`18` lines matching `does not depend on any axioms`, `0` non-zero axiom lines).
- **`lake env leanchecker --fresh CausalEndocrineGate && lake env leanchecker --fresh VerifyAxioms`:** **`RC=0`**.
- **Post-verification cleanup:** `lean/.lake` deleted (`DOT_LAKE=0`).

### B. C11 (`ASan + UBSan`) & CUDA `sm_86` SASS Audit
- **`make test-cpu`** (`-std=c11 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all`, leak detection enabled):
  `PASS: test_sili_vertical (slqw v4/v5 + neg controls + E8/D4/GL128/packed_q5 + A1..A4 + Center-2)`, **`stderr = 0 B`**.
- **`make lib`** (`-O3 -Wall -Wextra -Werror` + `nvcc -arch=sm_86 -maxrregcount=48 -Xptxas -v`):
  `0` warnings; all `26` `sm_86` CUDA kernels `<= 48` registers, `0 B` stack frame, `0 B` spill stores/loads.
- **`make sass-audit`:** `PASS: sass-audit verified LDL=0 / STL=0 on sm_86`.
- **Post-verification cleanup:** `make clean` executed -> **`ELF=0`**.

### C. Python `5x` Bit-Exact Determinism (`3x -I -B`, `-I -O -B`, `-I -B -W error`)
1. **`tests/test_eka1_adapter.py --upstream-meta-dir ... --verify-c11`** (against real upstream `config.json` & `model_safetensors_header.json` + compiled C11 `.so`):
   - `RC=0`, `overall_pass=True`, `upstream_meta_exact_parity=True` (`9,910/9,910` keys+dtypes+shapes), `packer_backbone_codec_matches=9,504/9,504`, `c11_native_loader_verified=True`, `negative_controls=22/22`.
   - Output SHA-256: `a513d45ceb7931279222575d747ab7084d58506c5f0ff92f75c491b1155a3b72`.
2. **`tests/test_eka1_adapter.py --verify-c11`** (`5/5` bit-exact with compiled C11 `.so`):
   - Unique SHAs: **`1/5`** -> `2939165d9af2424e7f00bf60ea2ae8bda190fc967928a89fad0874e29242339c`.
3. **`tests/test_eka1_adapter.py`** (post-cleanup `ELF=0` tree, `5/5` bit-exact):
   - Unique SHAs: **`1/5`** -> `aa00ab774726495f14d003beb4d8c7b2de8dcc84ec48bbcc2cd77876ba459c0c`.
4. **`tests/test_sili_vertical.py`** (with compiled C11 `.so`):
   - Torch-enabled venv Python (`5/5` bit-exact across `3x -I -B`, `-I -O -B`, `-I -B -W error`):
     Unique SHAs: **`1/5`** -> `f7e10581093acdad8996946f25343646b9ca50584a20b7fbf91a4c494af7a1c4`.
   - Bare system `python3` (`3/3` bit-exact via `audit-check` `-I -B`/`-I -O -B`/`-I -B -W error`):
     `747c147f8929ebf6f7bf038532931f033647215a33d5b9f57cf15f49e1e92e78`.
5. **Package vs Standalone (`-I -B`) `--plan-hf-jobs --namespace M-Labs` (`$0.00`):**
   - Bit-exact match (`d7f644fea295c180e3335a2892bf1d78fd880ffdd7667be7d965c99f94d07ac6`): `11` specs, `10` family IDs, `9` lineages, `total_usd_exact = 2173/50` (`$43.46`).

### D. Static Hygiene & `aletheia audit-check`
- **With `.so` built:** `r4_scripts_passed = 2/2` (`tests/test_sili_vertical.py` + `tests/test_eka1_adapter.py`, both `stdout_bit_identical=true`, `stderr_tail=""`), `lean_audit.clean = true`.
- **Final post-cleanup clean tree (`ELF=0`, `PYCACHE=0`, `DOT_LAKE=0`, `WEIGHTS=0`, `dirty=0`):**
  `aletheia audit-check ... --scripts tests/test_eka1_adapter.py --lean-audit --allow-project-import CausalEndocrineGate --safety-scan --include-host-hygiene` -> **`PASS`** (`26` files scanned, `0` CRLF, `0` pycache, `0` leaks, `0` syntax errors, `0` bare asserts, `0` Lean findings, `0` safety findings, `0` undecodable files, `0` path findings, `0` symlinks).
- **Forbidden internal ID / host-path grep across entire repo:** `0` matches.

---

## 3. Non-Blocking R2 `P2` Hardening Closures

All 10 R2 `P2` observations from `AUDIT_EKA1_ADAPTER_R2_DEC05.md` were closed during integration:
- `P2-1`: Zero duplicated codec math — `eka1_adapter.py` delegates `D4_SHIFT256_H64`, `E8_H64`, `NVFP4`, and `iris_fmix32_py` directly to `codecs_ref.py`.
- `P2-2`: `INT64_RAW` explicitly rejected inside float `evaluate_stage2_sqnr_gate` (`nc_18`).
- `P2-3`: `mamba2_concat_split_weights` returns real concatenated buffers + segment tables; verified bit-for-bit against split math plus swapped `[B, C]` order detection.
- `P2-4`: `read_safetensors_subset_raw` enforces exact `st_size` bounds and `max_tensor_bytes` / `max_tensor_elems` caps (`nc_14`).
- `P2-5`: Independent per-head MLA reference parameterized and verified over BOTH `rotary_interleaved=False` and `rotary_interleaved=True`.
- `P2-6`: `CrossShardScaleResolver.mark_consumed` rejects unknown companion keys (`ERR_UNKNOWN_COMPANION_KEY`, `nc_19`).
- `P2-7`: DeepSeek MLA alias classifier enforces strict layer bounds and MLA-slot membership (`nc_20`).
- `P2-8`: `write_slqw5_eka1` / `read_and_verify_slqw5` enforce 40-char pinned SHA, valid upstream weight dtypes, and `n_global + n_ssm <= num_layers` (`nc_21`).
- `P2-9`: Unrounded float error thresholds asserted directly in Python before summary reporting.
- `P2-10`: Non-finite (`NaN`/`±Inf`) inputs rejected fail-closed across all reference packers (`NVFP4`, `D4_SHIFT256_H64`, `E8_H64`, `MXFP8_G32`, `nc_22`).

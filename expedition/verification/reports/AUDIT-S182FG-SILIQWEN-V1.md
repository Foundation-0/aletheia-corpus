# SOP-11 External Non-Claude Adversarial Audit Report — SiliQwen 1.0 (`Track S182f` / `Track S182g`)

- **Audit Target A (Source Repository):** `$HOME/Projects/publish/siliqwen/` -> `Moissanite-Labs/siliqwen`
- **Audit Target B (HF Release Bundle):** `$HOME/hf-releases/staging-siliqwen-1.0-v1/` -> `ahrazzle/SiliQwen-1.0` (derived from `Qwen/Qwen2.5-1.5B`, Apache-2.0)
- **Pinned Receipts Audited:** `Track S182f` (`EXP-Q79b`, `PREREG-W22-SILIQWEN-V1`), `Track S182g` (`EXP-Q79c`), `Track S171` (`EXP-Q61b`), `Track S180c` (`EXP-Q74e`), `V0` anchor receipt (`Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw`)
- **SOP-11 Policy Compliance:** **2 independent non-Claude CLIs** (`muse` and `vibe`), `PYTHONDONTWRITEBYTECODE=1`, strictly blind prompts (zero model/vendor/tier/CLI names inside audit prompts), strictly CPU-only verification (`CUDA_VISIBLE_DEVICES=""`), zero Claude models/CLIs used anywhere.
- **Final R5 Joint Verdict:** **`PASS | HIGH=0 | MED=0`** (Vibe `PASS | HIGH=0 | MED=0 | LOW=3`; Muse `PASS | HIGH=0 | MED=0 | LOW=4`)

---

## 1. CLI Provenance Log (`SOP-11`)

| Round | Auditor CLI | Exact Invocation Flags & Blind Snapshot Provenance | Outcome |
| :--- | :--- | :--- | :--- |
| **R1** | `vibe` (`mistral-large-4-0`) | `PYTHONDONTWRITEBYTECODE=1 vibe --model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360 --output text` (`RC=0`) | `PASS` (`H=0, M=0, L=2`) |
| **R1** | `muse` (`muse-wonder-full-1.0`) | `PYTHONDONTWRITEBYTECODE=1 muse exec --json --model muse-wonder-full-1.0 --reasoning-effort low --max-model-steps 24` (R3 direct single-agent run: `12` calls, `1,269,343` in / `13,390` out tok, `RC=0`) | `NEEDS-FIX` (`H=2, M=9, L=6`) |
| **R2** | `vibe` (`mistral-large-4-0`) | `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` on `siliqwen_v1_audit_r2` (`RC=0`) | `PASS` (`H=0, M=0, L=0`) |
| **R2** | `muse` (`muse-wonder-full-1.0`) | `--model muse-wonder-full-1.0 --reasoning-effort low --max-model-steps 24 --parallel-tool-calls` (`15` calls, `1,674,617` in / `17,835` out tok, `RC=0`) | `NEEDS-FIX` (`H=0, M=3, L=5`) |
| **R3** | `vibe` (`mistral-large-4-0`) | Same R2 CLI flags on `siliqwen_v1_audit_r3` (`RC=0`) | `PASS` (`H=0, M=0, L=0`) |
| **R3** | `muse` (`muse-wonder-full-1.0`) | Same R2 CLI flags (`16` calls, `1,650,428` in / `12,516` out tok, `RC=0`) | `NEEDS-FIX` (`H=0, M=4, L=5`) |
| **R4** | `vibe` (`mistral-large-4-0`) | Same R2 CLI flags on `siliqwen_v1_audit_r4` (`RC=0`) | `PASS` (`H=0, M=0, L=1`) |
| **R4** | `muse` (`muse-wonder-full-1.0`) | Same R2 CLI flags (`8` calls, `879,142` in / `11,771` out tok, `RC=0`) | `NEEDS-FIX` (`H=0, M=1, L=3`) |
| **R5 (Final)** | `vibe` (`mistral-large-4-0`) | Same R2 CLI flags on `siliqwen_v1_audit_r5`, `prompt_v5` SHA-256 `826e8100fd1ad6409b355d08c2f4c8c638512e83652e071644375a796e92716f` (`RC=0`) | **`PASS` (`H=0, M=0, L=3`)** |
| **R5 (Final)** | `muse` (`muse-wonder-full-1.0`) | Same R2 CLI flags, `prompt_muse_v5` SHA-256 `c510769ae0c1bae5745fac1789a8279b11a9cfd7d259f599a9244ad144c53d60` (`13` calls, `1,636,685` in / `9,946` out tok, `RC=0`) | **`PASS` (`H=0, M=0, L=4`)** |

- **Final Audited R5 Snapshot Manifest SHA-256:** `573baa8fc487c1bedf69027f877e25bab547765919cda27f4b7d7ab1a2849914` (deleted cleanly after audit per hygiene cleanup)
- **Final Audited `model.safetensors` SHA-256:** `7b89e915890abe105433f7d9cb73ecdee641a6fc3ebcf73c0914be434205f699` (`1,359,683,413` B)
- **Final Audited `siliquant_verification_receipt.json` SHA-256:** `457826d4765d88143febbf033eb84a230d8aea53e4bd8d419dbbf5f863528dbc`

---

## 2. Findings & Remediation Closure Matrix (`R1`–`R5`)

All `HIGH` (`2`) and `MED` (`16` across R1–R4) findings raised by either non-Claude CLI were resolved and verified closed by both CLIs at **R5 (`HIGH: 0 · MED: 0`)**:

1. **R1 `HIGH-1` (`kernels/canonical_hoist_sm86.cuh:87`) — FIXED & VERIFIED:** Replaced strided shared-memory CUDA reduction in `tree_reduce_128_sm86` with adjacent-pair `smem_128[2*tid] + smem_128[2*tid+1]` tree matching Python/C++20 `canonical_tree_sum_f32`; added `SILIQWEN_P223C_CUDA_SELFTEST` instantiation, cross-language `0xbe71fa60` golden check in CI & `test_siliqwen_cpu.py`, and accurate README CPU-CI vs `sm_86` hardware scoping (closes R2 `MED-3` & R3 `MED-4`).
2. **R1 `HIGH-2` (`siliqwen/es_piwl.py:415-545`) — FIXED & VERIFIED:** Added `_sync_module_packed_buffers()` and `sync_packed_buffers()` (`repack_buffers=True` default) so `FTPiwlState.commit()`, `load_snapshot_cpu()`, and `restore()` immediately repack `qquot`/`qham11`/`qov_*` buffers and persist across cache invalidation; verified via `test_siliqwen_torch.py:test_04` and documented `repack_buffers=False` semantics (`R2 LOW-2`).
3. **R1 `MED-1` (`staging/configuration_siliquant.py`, `modeling_siliquant.py`) — FIXED & VERIFIED:** Synced full `SiliquantConfig` (`siliquant_mxfp8_layer_map`), `SiliquantForCausalLM` (`SiliquantMXFP8Linear`), and full map validation across `Moissanite-Labs/siliqwen` and HF staging (`R1`..`R5`).
4. **R1 `MED-2` (`README.md`, `dequant.py`, receipt) — FIXED & VERIFIED:** Labeled `5.4494`/`5.4498` explicitly as **`quantized-linear-only bpw`** (`L1..26` `A_16` `5.2339` + `L0/27` `MXFP8` `8.25`), juxtaposed explicitly with the full-file ratio `~7.05 bpw` (`7.0463` across `1,543,714,304` params).
5. **R1 `MED-3` (Receipt SHA-256 chain) — FIXED & VERIFIED:** Replaced contradictory `"upload_authorized": false` with `stage1_upload_authorized: false`, pinned `stage1_original_receipt_sha256: "740a79af2da7ec4b226fd7b1608ba59931bf1c4804a6ef1949ad53ed460cce7f"`, and recorded `receipt_regenerated_reason` over unchanged `model.safetensors = 7b89e915...`.
6. **R1 `MED-4` (Kernel sync & container disclosure) — FIXED & VERIFIED:** Synced `avx512_a16_blockh4.c` and `sm86_a16_blockh4.cu` byte-for-byte across both trees, added explicit kernel-vs-container disclosure to `publish/README.md`, and added `-mavx512*` intrinsics compile job to CI & `Makefile check-avx512`.
7. **R1 `MED-5` (`siliqwen/sililoop.py`) — FIXED & VERIFIED:** Added `norm_params` (`86,016` @ `h=1536`) to `sililoop_param_budget()` (`2,881,536` params / `5,763,072` B @ `r=16`, `5,634,048` @ `r=32`) and constructed `SiliLoopMessageGate` + `message_query` in `torch.bfloat16` matching `controller_bf16_bytes` (closes R3 `MED-2`).
8. **R1 `MED-6` (`siliqwen/gauges.py`) — FIXED & VERIFIED:** Scoped docstrings/README accurately (`G1/G2` compensated, `G3/G4` `q/k/v` bias BF16-rounded under `bias_bf16_round=True`); fixed `apply_reverse_functor_gauges(..., norm_bf16_round=False)` to return `float64` layer tensors even from `bfloat16` state dicts (closes R3 `MED-1`) and verified in `test_siliqwen_torch.py:test_03`.
9. **R1 `MED-7` (Pinned receipts) — FIXED & VERIFIED:** Added `s171_EXP-Q61b_SUMMARY.json`, `s180c_STAGE1_VERDICT_COMPACT.json`, and `v0_RECEIPT_SUMMARY.json` to verified receipts (`V0 = 1,319,757,780 B`, `V1` explicitly marked as in-memory `F1b` base prior to ES).
10. **R1 `MED-8` (`staging/LICENSE`) — FIXED & VERIFIED:** Added full 190-line Apache-2.0 `LICENSE` (`da4a1fa2...`) to HF bundle, `SHA256SUMS` (`14` entries), and receipt `file_sha256` (`15` entries incl. `SHA256SUMS`, zero cycles).
11. **R1 `MED-9` (`siliqwen/specdec.py`) — FIXED & VERIFIED:** Preallocated CUDA Graph replay buffers (`s_offsets`, `s_le`, `neg_inf_val`), parameterized `warmup_seq_len`, added `set_seq_len(pos_i)` inside `step_graph()`, added `inspect.signature` cache-kwarg shim + `.layers` guard, and narrowed `pyproject.toml` `[torch]` extra to `transformers>=5.0,<6.0` (closes R2 `MED-2` & R3 `MED-3`).
12. **R2 `MED-1` (`siliqwen/quant.py:307`) — FIXED & VERIFIED:** Fixed `_quantize_a16_ball_chunk` outlier shrink-scale adjustment (`hi_adj[out_m] = hi[out_m] / s_lo`) so dequantized weights preserve outlier magnitude; verified in `test_siliqwen_torch.py:test_02`.
13. **R4 `MED-1` (`siliqwen/mxfp8.py:23`) — FIXED & VERIFIED:** Unified `0.0` / `-0.0` encoding to `0x00` / `UE8M0=127` across both pure-Python and torch paths in both all-zero and mixed blocks; verified py-vs-torch byte parity test in `test_siliqwen_torch.py:test_02`.
14. **R1–R4 `[LOW]` Polish:** Fixed `Makefile NVCC` fallback, root-only receipt exclusion in `dequant.py`/`siliquant_dequant.py`, strict JSON loader in `staging/siliquant_dequant.py`, `setuptools>=61.0,<85.0`, seeded per-module `_seeded_normal_init` across devices in `modeling_siliquant.py`, full `SiliquantConfig` map validation, `pair_batched` docs in `hoist.py`, and accurate `SHA256SUMS`/SECDED wording in staging `README.md`.

### Remaining Harmless `LOW` Observations at `R5` (`HIGH: 0 · MED: 0`)
- `kernels/sm86_a16_blockh4.cu`: `h_err` counts error warps/lanes rather than individual block count (`0` vs nonzero verdict preserved; non-instantiated float GEMV kernel template noted by Vibe).
- `pyproject.toml:9`: `license = {text = "Apache-2.0"}` pre-PEP-639 style remains valid under `<85.0`.
- `siliqwen/modeling_siliquant.py:930`: `meta` device branch uses unseeded `.normal_()` (no data materialized on `meta`).
- `siliqwen/gauges.py:382`: non-layer pass-through tensors (embeddings/final norm) retain input dtype while `model.layers.*` tensors preserve `float64`; `siliquant_bpw_target` is unchecked metadata.

---

## 3. Deterministic Local Verification Summary (`CPU-Only`, Post-Final Edit)

- `make test-cpu && make check-avx512 && make check-zero-spill && make clean`: **PASS** (`avx512_a16_blockh4` scalar fallback `0` mismatches, `-mavx512f/-bw/-vbmi/-vnni/-vpopcntdq` compile `0` warnings, `canonical_reduce_cpp20_test` `sum_bits=0xbe71fa60 eq=1`, `ZERO_SPILL_VERIFIED=1` across `sm86_a16_blockh4.cu` & `canonical_hoist_sm86.cuh`, zero ELF/build files remaining).
- **Cross-Language `P223c` `0`-ULP Check:** Python `canonical_tree_sum_f32` matches C++20 `0xbe71fa60` bit-for-bit (`P223C_PY_CPP_0ULP_PASS=0xbe71fa60`).
- **`3x -I` CPU Suite (`tests/test_siliqwen_cpu.py`):** **PASS** `6/6 OK` in `-I -B`, `-I -O -B`, and `-I -B -W error`.
- **`3x -I` Torch CPU Suite (`tests/test_siliqwen_torch.py`, `CUDA_VISIBLE_DEVICES=""`):** **PASS** `4/4 OK` in `-I -B`, `-I -O -B`, and `-I -B -W error`.
- **Staging Integrity & Remote-Code Config Check:** `sha256sum -c SHA256SUMS` **14/14 OK**; standalone `SiliquantConfig` loaded `config.json` (`182` A_16 + `14` MXFP8 layers).
- **Aletheia 2.1.0 `audit-check`:** **PASS** on `$HOME/Projects/publish/siliqwen` (`26` files, `--safety-scan --strict-unseeded --strict-ancestors`, `0` findings), **PASS** on `$HOME/hf-releases/staging-siliqwen-1.0-v1` (`16` files, `--strict-unseeded --strict-ancestors`), and **PASS** on the staging 13-file text/code bundle copy with `--safety-scan --strict-unseeded --strict-ancestors` (`0` findings).

**Gate Authorization:** `HIGH=0, MED=0` achieved on both independent non-Claude CLIs; cleared for `SOP-14` (`Moissanite-Labs/siliqwen`) and `SOP-13` (`ahrazzle/SiliQwen-1.0`) public release.

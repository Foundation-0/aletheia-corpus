# Adversarial Audit Report: Track S234 (SiliQwen-3.0) — Round 1

- **Verdict:** `FAIL_FIX_REQUIRED`
- **Verified Counts:** `2 CRITICAL / 1 HIGH / 4 MEDIUM / 6 LOW` (2 false positives rejected with proof)
- **Auditors:** Blinded 2-CLI independent audit (`vibe` `mistral-large-4-0`, `RC=0`; `qwen` `qwen4-max`, `RC=0`)
- **Scope:** `$HOME/Projects/expedition/track-s234-siliqwen-v3/` + `$HOME/hf-releases/staging-siliqwen-3.0/` (CPU-only, zero GPU, zero HF upload)

## 1. Independent Pre-Checks (Router-Verified)

| Check | Command / Target | Result |
|---|---|---|
| CPU ASan+UBSan selftest + clean | `make test-cpu && make clean` | `PASS` (`CPU_SELFTEST_PASS`, `0` ELF binaries left) |
| Aletheia safety & hygiene | `aletheia audit-check ... --safety-scan --include-host-hygiene --strict-ancestors` | `PASS` (`10` files, `0` leaks, `0` safety findings) |
| Verifier `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) | `verify_s234_siliqwen_v3.py --check` | `PASS` (`45/45` R5 controls, `12` staging files, `HONEST_PARTIAL_KILL_GATE_DISCLOSURE`) |
| CPU test suite `3x -I` | `test_s234_cpu.py` | `PASS` (`7/7` tests `OK` across all 3 flag sets) |
| Staging checksums | `cd $HOME/hf-releases/staging-siliqwen-3.0 && sha256sum -c SHA256SUMS` | `PASS` (`12/12 OK`) |
| HF publish dry-run | `publish_hf_artifact.sh --type model --repo ahrazzle/SiliQwen-3.0 ... --dry-run` | `PASS` (`DRY_RUN_COMPLETE=PASS`) |

## 2. Verified Findings

### CRITICAL (2)
- **`S234-R1-C1`** (`staging-siliqwen-3.0/run_siliqwen3_inference.py:280-281`, flagged by both auditors): U-1 nibble dequantization uses `(packed & 0x0F) - 8` / `((packed >> 4) & 0x0F) - 8`, omitting the canonical `^ 8` sign-offset used in `verify_s234_siliqwen_v3.py:1609-1610` and CUDA `decode8_to_h2`. Public `--prompt` generation scrambles every U-1 weight while `--verify` (header/CRC only) still reports `PASS`.
- **`S234-R1-C2`** (`staging-siliqwen-3.0/run_siliqwen3_inference.py:264,297-299,316`, flagged by Auditor B): Layer descriptor is unpacked as `<22I` with `lin_q..lin_d` bound to `lm[0..6]`, whereas the canonical `.slqw` v2 layout (`verify_s234_siliqwen_v3.py:1634,1642`) is `<10I6Q` where `lm[0..1]` are `layer_idx, is_mxfp8` and `lm[10..15]` are `u64` norm/bias offsets (`final_off` at `:316` also reads misaligned fields). Public runner loads wrong tensors, biases, and `final_nw`.

### HIGH (1)
- **`S234-R1-H1`** (`staging-siliqwen-3.0/run_siliqwen3_inference.py:217-224`, flagged by Auditor B): `_rad(seed)` builds 128 Rademacher signs from 2 `splitmix64` calls × 64 bits (`(w >> b) & 1`), diverging from the canonical 128 successive `splitmix64` calls × bit 0 (`verify_s234_siliqwen_v3.py:400-406`, CUDA `generate_kv_sign_masks_128_cpu`). Public runner's `H_8 x Had.16.3` KV rotation matrices diverge from the verified engine.

### MEDIUM (4)
- **`S234-R1-M1`** (`staging-siliqwen-3.0/verification_receipt.json:229`, `track-s234-siliqwen-v3/verify_s234_siliqwen_v3.py:905,914-918`, flagged by both auditors): Public `verification_receipt.json` leaks internal track ID `s234` via `cuda_bench_summary.schema: "aletheia.s234.sm86_bench.v1"`, enforced verbatim by `_strict_json_eq(..., verdict["cuda_bench"])` (`:905`), while `rx_internal` (`:914-918`) misses bare `s234` / `aletheia.s234.*`.
- **`S234-R1-M2`** (`track-s234-siliqwen-v3/s234_qwen2_kernels_sm86.cu:47,2146,2199`, flagged by Auditor B): `c_v720_cb` has 720 `float4` entries (`:47`), but V720 decode indexes `c_v720_cb[w16 & 0x3FFu]` (10-bit range `0..1023`) without clamping or canary poisoning; corrupted KV indices `720..1023` silently read OOB constant memory.
- **`S234-R1-M3`** (`track-s234-siliqwen-v3/s234_qwen2_arena.hpp:870,933-938`, flagged by Auditor B): `telemetry_complete` does not require `fn_thr_` to be non-null or succeed; if throttle-reason sampling fails or is unavailable, `throttle_or_` and `unknown_bits` remain `0` and `telemetry_complete` still evaluates `true`.
- **`S234-R1-M4`** (`track-s234-siliqwen-v3/verify_s234_siliqwen_v3.py:2254`, flagged by Auditor B): `run_check` silently skips `verify_staging_bundle` (`{"staged": False}`) when `hf_staging_dir` is absent and still emits `"check": "PASS"`.

### LOW (6)
- **`S234-R1-L1`** (`staging-siliqwen-3.0/run_siliqwen3_inference.py:248`): 2-bit E5M2 scale floor clamped at `1e-4` vs canonical `2^-16` (`1/65536`).
- **`S234-R1-L2`** (`staging-siliqwen-3.0/run_siliqwen3_inference.py:39-58`): `EXPECTED_CONFIG_PARITY` checks 18 fields (omits `rope_scaling`), vs 19 in `verify_s234_siliqwen_v3.py`.
- **`S234-R1-L3`** (`track-s234-siliqwen-v3/s234_qwen2_bench_sm86.cu:746`): `stats.bidir_gbps = stats.copy_gbps * 2.0` reports effective read+write bus throughput from unidirectional `cudaMemcpyDeviceToDevice` rather than concurrent bidirectional traffic.
- **`S234-R1-L4`** (`track-s234-siliqwen-v3/verify_s234_siliqwen_v3.py:618`): Exact-Q AST guard blocks `ast.Name` calls in `forbidden_exact_calls` but not `ast.Attribute` calls (e.g., `math.sqrt`).
- **`S234-R1-L5`** (`track-s234-siliqwen-v3/s234_qwen2_bench_sm86.cu:679-715`): Selftest KV gates run at `pos=0` (`T=1`) with cosine similarity only (mitigated by 64-step parity gate).
- **`S234-R1-L6`** (`s234_qwen2_bench_sm86.cu:1958-1962`, `STAGE1_VERDICT.json:328`, `s234_qwen2_kernels_sm86.cu:867,920`, `run_siliqwen3_inference.py:333`): `t16k` arms use `nvml_target_s=0.0`; `STAGE1_VERDICT.json` has stale `files_scanned=7` vs 10 track files; BF16 KV kernels return/clamp on OOB `pos` without canary poison; `run_generate` reads `config.json` via `Path.read_text` rather than `O_NOFOLLOW`.

## 3. Rejected False Positives (With Proof)

1. **Auditor A (`h8_had163_fwd_128_smem_dev` / `inv_128_smem_dev` double-scaling claim, `s234_qwen2_kernels_sm86.cu:1827-1882`):** Claimed `0.08838834764831845f` (`1/sqrt(128)`) caused a `1/16` roundtrip error. **Rejected:** `Had.16.3` (`:1836-1840`, `:1873-1877`) and `H_8` (`:1846-1849`, `:1862-1865`) perform unscaled `±1` sums without `0.25f`, so multiplying once by `1/sqrt(128) = (1/4)*(1/sqrt(8))` at `:1850` and `:1878` yields an exact orthogonal roundtrip (`fwd ∘ inv = I`).
2. **Auditor B (`staging-siliqwen-3.0/SHA256SUMS` missing 4 large files in snapshot):** **Rejected:** The 4 multi-MB/GB files (`siliqwen_2.0_u1_mxfp8.slqw`, `tokenizer.json`, `merges.txt`, `vocab.json`) were intentionally excluded from the lightweight audit snapshot; `sha256sum -c SHA256SUMS` on `$HOME/hf-releases/staging-siliqwen-3.0/` passed `12/12 OK`.

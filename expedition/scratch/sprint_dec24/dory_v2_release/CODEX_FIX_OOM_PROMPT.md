# Codex Surgical Fix: Chunked FP64 SQNR & Giant-Tensor VRAM Bound for `dory_v2_release` (`gpt-6.2-sol`, CPU-only)

Live RTX 3080 run (`run_dory_v2_release_gpu.sh both`) passed ALL 6 CPU gates cleanly and failed with `torch.OutOfMemoryError` at `quant_core.py:306` (`compute_sqnr_db`) during `quantize_dory_v2_release.py:625` (`quantize_symmetric_int_g64` on a giant `embed_tokens`/`lm_head`-scale tensor):
```
File "quantize_dory_v2_release.py", line 625: q_i8, sc_f16, st = quantize_symmetric_int_g64(w, bits=8, group_size=64)
File "quant_core.py", line 730: sqnr = compute_sqnr_db(wf, dq)
File "quant_core.py", line 306: a64 = approx.detach().to(torch.float64)
torch.OutOfMemoryError: CUDA out of memory. Tried to allocate 3.00 GiB. GPU 0 has 7.71 GiB total, 6.46 GiB allocated.
```

## Strict Constraints
- CPU-only (`CUDA_VISIBLE_DEVICES=""`), **ZERO GPU usage**, **ZERO `lake build`**, **ZERO weight writes inside `expedition/` (`WEIGHTS=0`)**, **ZERO bare `assert`s (`R4`)**, **ZERO `pycache` (`-I -B`, `PYTHONDONTWRITEBYTECODE=1`)**.
- Work ONLY in `$HOME/Projects/expedition/scratch/sprint_dec24/dory_v2_release/`.

## Required Fix
1. **Row-Chunked Exact FP64 `compute_sqnr_db(ref, approx, chunk_elems=1_048_576)` in `quant_core.py`:**
   - Never materialize full-tensor `float64` copies of `ref` or `approx`! Flatten/slice in deterministic chunks (`<= 1_048_576` elements = `8 MiB` FP64!), accumulate exact FP64 scalar `sig_sq` and `err_sq`, and preserve exact edge-case handling (`err_sq == 0`, `sig_sq == 0`, finite checks).
2. **Bounded-VRAM Giant-Tensor Quantization in `quant_core.py` & `quantize_dory_v2_release.py`:**
   - Audit EVERY function called by `build_gpu_checkpoint` (`quantize_symmetric_int_g64`, `quantize_tier1_layer`, `quantize_tier2_layer`, `fused_tfp6_ih4_beam`, dequant/SQNR checks) for full-tensor temporary allocations on giant tensors (`embed_tokens`, `lm_head`, `numel > 8_000_000` or `>= 100M` params!).
   - In `quantize_symmetric_int_g64`: process row-chunks (e.g., `chunk_rows = 4096`) when `w.ndim == 2 and w.numel() > 8_388_608`, computing exact per-group scales/int8/int4 and accumulating exact chunked FP64 SQNR without ever holding multiple `1.5–3.0 GiB` copies on GPU!
   - In `build_gpu_checkpoint`: move finished packed tensors immediately to CPU (pinned/regular CPU tensor for safetensors export) and `del` GPU temporaries so peak GPU VRAM across ALL 52 layers + `embed_tokens` + `lm_head` stays strictly `< 3.0 GiB` on an `8 GiB` RTX 3080!
   - Also check `validate_sop13_release_bundle` minor note from `BLINDED_DORY_V2_R1_REPORT.md` ONLY if trivial without changing semantics (optional; do NOT break any existing tests!).
3. **Regression Test & Full Verification:**
   - Add a CPU regression test in `test_dory_v2_release_cpu.py` proving chunked `compute_sqnr_db` matches unchunked FP64 to `< 1e-12` dB AND verifying chunked `quantize_symmetric_int_g64` (`bits=8`, `group_size=64`) is bit-exact (`0` diffs in `q_i8` and `sc_f16`, SQNR diff `< 1e-12` dB) against unchunked reference on a multi-chunk `2D` tensor!
   - Run `3x R4` verification (`-I -B`, `-I -O -B`, `-I -B -W error`) using `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 TRITON_DEFAULT_FP_FUSION=1 PYTHONDONTWRITEBYTECODE=1` on `test_dory_v2_release_cpu.py` — verify ALL gates PASS and byte-identical!
   - Regenerate `SHA256SUMS` covering all `6` tracked release files (`quant_core.py`, `fused_tfp6_ih4_beam.py`, `quantize_dory_v2_release.py`, `test_dory_v2_release_cpu.py`, `run_dory_v2_release_gpu.sh`, `DORY_V2_RELEASE_PLAN.md`), verify `sha256sum -c SHA256SUMS` `6/6 OK`, and compute `sha256sum SHA256SUMS`.
   - Run `$HOME/.local/bin/aletheia audit-check $HOME/Projects/expedition/scratch/sprint_dec24/dory_v2_release` -> PASS (`0` bare asserts, `0` pycache, `0` leaks).
4. Return a concise `<=10` line receipt with modified files, exact chunking limits, `3x R4` result, new `SHA256SUMS` SHA-256, and peak VRAM estimate.

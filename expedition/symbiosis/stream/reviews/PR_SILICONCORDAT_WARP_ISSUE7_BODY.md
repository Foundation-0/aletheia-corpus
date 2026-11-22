Closes #7.

## Summary

Removes all `numpy` (and transitive `weft` -> `numpy`) imports from `warp`'s live Stage 1–4 `llama-server` smoke test path so the repository's zero-dependency Python 3 standard-library guarantee (`README.md`, `PLAN.md`, `pyproject.toml`) holds across both offline and live Stage 1–4 execution.

Previously, running `tests/test_live_llama_smoke.py` with `WARP_LIVE_LLAMA_TEST=1` and `WARP_LIVE_BASE_GGUF` set failed immediately with `ModuleNotFoundError: No module named 'numpy'` at `tests/test_live_llama_smoke.py:145` (and would also fail transitively via `weft` imports even if line 145 alone were removed).

### Changes

- **`tests/live_gguf_stdlib.py`** (pure Python 3 standard library, zero third-party dependencies):
  - `read_gguf_model_geometry(path, *, tensor_names=None)`: Reads GGUF v3 headers, metadata (supporting all standard GGUF scalar/string/array value types with $O(1)$ seek skipping over `tokenizer.*` arrays and depth-capped nested arrays), and tensor shape descriptors without reading multi-GB weight payloads or importing `numpy`/`weft`.
  - `build_deterministic_f16_lora_and_cert(d_out, d_in, *, rank=4, seed=20261119, radix_scale_exp2=24, projector_epoch=0)`: Generates deterministic, bounded IEEE-754 F16 LoRA factors `(B, A)` via `random.Random` + `struct.pack("<e")` and computes exact post-quantization integer `FixedRadixCertificate` bounds (`Tr(G_B G_A) / 2^96` exact ceiling, conservative `spectral_norm_sq_scaled <= frobenius_sq_scaled`, canonical `weft`-compatible JSON and SHA-256 digest).
  - `write_gguf_lora_stdlib(...)`: Emits byte-deterministic, 32-byte aligned GGUF v3 F16 LoRA binaries (`adapter.lora.alpha = float(rank)`, `general.type = "adapter"`, `adapter.type = "lora"`, `<tensor>.lora_a` / `<tensor>.lora_b` in ggml column-major dimension order) compatible with both `llama-server` and Stage 2 GGUF certificate binding (#13). Defaults `extra_metadata=None`, rejects overrides of reserved GGUF header/alignment keys (including `general.alignment`), rejects invalid UTF-8 surrogates and non-mapping metadata containers, and converts `float`/float32/F16 overflows (including `10**400`) to `ValueError`.
  - `build_llama_server_lora_flags_stdlib(...)`: Emits the fail-closed `llama-server` CLI flags (`--lora-scaled`, `--lora-init-without-apply`, `--slots`, `--no-cache-idle-slots`, `--slot-prompt-similarity 0.0`, `--ctx-checkpoints 0`, optional `--slot-save-path`), rejecting bare `str`/`bytes` containers, empty/blank/`.`, NUL/surrogate paths, `,` and `:` `--lora-scaled` list-injection characters, and `initial_scale` float overflows with `ValueError`.
- **`tests/test_live_llama_smoke.py`**:
  - Replaced `import numpy as np` and `from weft.*` imports with `tests.live_gguf_stdlib`.
  - Updated `_live_full_stack_enabled()` so `WARP_LIVE_LLAMA_TEST=1` + `WARP_LIVE_BASE_GGUF` suffices on its own without requiring `WEFT_SRC` (still 100% compatible when `WEFT_SRC` is set in existing scripts/commands).
  - Replaced the bare `assert llama_bin is not None` with an explicit `if llama_bin is None: self.fail(...)` so the test module stays `-O`-safe (`bare_assert_count: 0`).
- **`tests/test_zero_dependency_live_path.py`** (zero bare `assert`s):
  - AST guard asserting zero `import numpy`, `from numpy`, `import weft`, or `from weft` statements anywhere across `src/` and `tests/`.
  - End-to-end Stage 1 -> Stage 2 -> Stage 3 -> Stage 4 -> `warp_kill_switch` -> `LedgerVerifier.verify_file` replay over Unix RPC against a synthetic GGUF v3 base model and `MockLlamaServer` with `sys.modules["numpy"] = None` and `sys.modules["weft"] = None` hard-blocked.
  - Exhaustive fail-closed negative and boundary tests covering every parser, writer, certificate-builder, and CLI-flag guard in `tests/live_gguf_stdlib.py`.

## Verification

- **Isolated `-I` 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`):** `python3 <flags> tests/test_zero_dependency_live_path.py` -> **`3/3` passed** in all 3 modes (with `numpy` and `weft` hard-blocked).
- **Exact Issue #7 command path (`PYTHONPATH=src`):** `PYTHONPATH=src python3 -B -W error -m unittest tests/test_live_llama_smoke.py -v` -> **`4` tests (`3` passed, `1` live-`llama-server` skipped)**, `0` errors.
- **Full repository test suite (`-B`, `-O -B`, `-B -W error`, `PYTHONDONTWRITEBYTECODE=1`):** `PYTHONPATH=src:. python3 <flags> -m unittest discover -s tests` -> **`61` tests (`60` passed, `1` live-`llama-server` skipped)**, `0` failures, `0` warnings.
- **Mutation & `BoolOp` verification (`aletheia v2.0.0 mutate --max-mutants 0 --work-root . --add-cwd`, under `-I -O -B`):**
  - `tests/live_gguf_stdlib.py`: **`50/50` (`100.0%`) KILLED**, `0` survived (`truncated=False`).
  - Exhaustive AST `BoolOp` (`and` <-> `or`) sweep on `tests/live_gguf_stdlib.py`: **`11/11` (`100.0%`) KILLED**, `0` survived.
- **Static & safety hygiene (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** `PASS` on `src/` (`11` `.py` files), `tests/live_gguf_stdlib.py`, `tests/test_live_llama_smoke.py`, and `tests/test_zero_dependency_live_path.py` (`0` bare `assert`s, `0` leaks, `0` CRLF, `0` pycache, `0` safety findings). (`0` `.github/workflows/` changes; read-only `git merge-tree` against #11, #13/PR #18, and Draft PR #14 all exit `0`.)

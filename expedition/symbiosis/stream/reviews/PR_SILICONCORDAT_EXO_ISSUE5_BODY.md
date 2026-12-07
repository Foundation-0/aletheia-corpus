Closes #5.

## Summary

Removes the direct `import numpy as np` and all NumPy usage from `examples/vertical_splice_demo.py` so **`siliconcordat/exo` itself (`src/exo/`, `examples/`, and `tests/`) has zero `numpy` or third-party package imports** (dynamically importing optional sibling `weft` and `warp_modeld` only when live `WEFT_SRC`/`WARP_SRC` runs are invoked), and clarifies the honest sibling dependency boundary in `README.md` and `docs/VERTICAL-INTEGRATION.md` (`siliconcordat/weft` itself requires `numpy>=1.26` per `weft/pyproject.toml`).

### Problem Reproduced (Pre-Patch on `cb78b86`)
- `examples/vertical_splice_demo.py:127` directly executed `import numpy as np` inside `_load_sibling_modules(env)`, causing `ModuleNotFoundError: No module named 'numpy'` directly inside `exo` whenever `numpy` was absent.
- `docs/VERTICAL-INTEGRATION.md` and `README.md` described the vertical-integration setup as zero-dependency without noting that sibling `siliconcordat/weft` declares `numpy>=1.26` in `weft/pyproject.toml`.

### Changes
- **`examples/vertical_splice_demo.py`**
  - Removed `import numpy as np` and all `np.*` calls completely.
  - Added pure-stdlib helpers (`_f32`, `_require_finite_real`, `_require_positive_dim`, `_Matrix2D`, `_rand_normal_matrix`, `_ones_matrix`, `_matmul_2d`, `_add_2d`, `_scale_2d`, `_frobenius_norm_2d`) using `math`, `random.Random`, and `struct`.
  - `_Matrix2D` subclasses `list` and exposes `.shape`, `.size`, `.ndim`, `.copy()`, `.to_f32()`, and `.to_f32_bytes()`, keeping full compatibility with live `siliconcordat/weft`'s `np.ascontiguousarray(..., dtype=np.float64)` and `.size` checks without importing `numpy` anywhere in `exo`.
  - Updated `_write_synthetic_safetensors`, `_create_synthetic_checkpoint`, `_compile_domain_adapter`, and `run_vertical_stack_demo` to run purely on `_Matrix2D` and stdlib `struct.pack("<f", ...)`.
  - Wrapped sibling `weft` imports in `_load_sibling_modules` so that if sibling `weft` raises `ModuleNotFoundError` for a third-party dependency (such as `numpy`), the error honestly identifies sibling `weft`'s requirement rather than an `exo`-side import.
- **`README.md` & `docs/VERTICAL-INTEGRATION.md`**
  - Explicitly distinguish core `exo` (`src/exo/` and offline tests: 100% Python 3.10+ stdlib, zero third-party packages) and `examples/vertical_splice_demo.py` (zero `numpy` in `exo`, dynamically importing optional sibling `weft`/`warp_modeld` only on live runs) from sibling `siliconcordat/weft`'s `numpy>=1.26` requirement.
  - Updated `docs/VERTICAL-INTEGRATION.md` offline test count (`45` discovered: `43` passed, `2` skipped) and separated the historical pre-Issue `#5` baseline live run table from the deterministic stdlib `random.Random(20261119)` synthetic weights (removing stale NumPy-RNG digest prefixes).
- **`tests/test_vertical_stack_stdlib.py` (new)**
  - Dedicated zero-bare-assert R5 regression suite (`5` test methods) verifying:
    1. AST scan across all `.py` files in `src/`, `examples/`, and `tests/` confirms **zero `numpy` imports** in `exo`.
    2. Fresh isolated subprocess (`python3 -I -B`) with a `sys.meta_path` blocker forbidding `numpy` imports every `exo.*` module and `examples/vertical_splice_demo.py` cleanly.
    3. Full unit and negative-boundary coverage of `_Matrix2D` and all pure-stdlib matrix helpers (including `bool`, `NaN`/`±Inf`, `10**400` overflow, ragged/empty inputs, non-positive dims, and shape mismatches).
    4. End-to-end synthetic Safetensors binary framing, checkpoint creation, and `_compile_domain_adapter` execution against pure-stdlib stubs with `sys.modules["numpy"] = None`.
    5. Honest `ModuleNotFoundError` attribution when sibling `weft` is missing `numpy` versus missing `weft` itself, with full `sys.path` / `sys.modules` isolation so the test remains deterministic even when a real `WEFT_SRC` is already on `PYTHONPATH`.

### Verification
- **Full test suite (`-B`, `-O -B`, `-B -W error`):** `PYTHONPATH=src python3 <flags> -m unittest discover -s tests` -> **`45` tests (`43` passed, `2` sibling-env skipped)**, `0` failures, `0` warnings.
- **Isolated `-I` 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`):** `python3 <flags> tests/test_vertical_stack_stdlib.py` -> **`5/5` passed** in all 3 modes.
- **Mutation testing (`aletheia v2.0.0 mutate --max-mutants 0`, under `-I -O -B`):** `examples/vertical_splice_demo.py` -> **`14/14` (`100.0%`)** of all newly added/modified guards (`L130..L255`) KILLED (`0` survived on modified lines; `truncated=False`).
- **Static & safety hygiene (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** `PASS` on `src/`, `examples/vertical_splice_demo.py`, `tests/test_vertical_stack_stdlib.py`, `README.md`, and `docs/VERTICAL-INTEGRATION.md` (`0` bare `assert`s, `0` leaks, `0` CRLF, `0` safety findings, `0` `.github/workflows/` changes).
- **Merge compatibility with Issue `#7` and Issue `#8` fix branches:** Verified conflict-free (`git merge-tree --write-tree` exit `0` against both branches, zero overlapping hunks).

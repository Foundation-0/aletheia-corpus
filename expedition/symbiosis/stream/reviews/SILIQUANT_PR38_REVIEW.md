# Independent Executable Review: `Moissanite-Labs/siliquant#38` (`@orda-aska`)

- **Repository:** `Moissanite-Labs/siliquant` (`isPrivate: false`, public)
- **PR:** `#38` (*"shape: validate floats when reading packed files"*, `OPEN`, `draft: false`, `MERGEABLE`, `Fixes #29`)
- **Pinned Head SHA:** `26d17601973beba3c5743f0f647b4d089d0d2e16`
- **Pinned Base SHA:** `bee2545f760f8f882d628090d6900e403e456cda` (post-`#12` `origin/main`, `REV_LIST=0 1`, `git merge-tree` clean `rc=0`, tree `1140c1a51bf0843f6ac25121a1a8d4d3c767f7b4`, `GHA_DIFF=0`)
- **Changed Files (`+18/-0`, `git diff --check` clean):**
  - `shape/ballpack.py` (`+6/-0`, `389` L, `19,085` B, SHA-256 `c73c2f6de3da28cfde78674b0a3f6b864aa757077d809d349763b4da51a8d9eb`)
  - `shape/test_ballpack.py` (`+12/-0`, `301` L, `15,422` B, SHA-256 `8a5c7eaa00b447ead7bfe5a732cfbb762054ca544fd2be8b4871f3dec4f1e7bc`)
- **Recommended GitHub Action:** **`APPROVE`** (`0` blocking defects)

---

## Ready-to-Post GitHub Review Body (`APPROVE`)

**`APPROVE`** at `26d17601973beba3c5743f0f647b4d089d0d2e16` (`Fixes #29`).

Minimal, exact, and cleanly scoped closure of `#29`. Verified independently from a read-only checkout:

### 1. Exact Closure of Issue `#29` (`shape/ballpack.py:340-341, 349-350, 363-364`)
- **`top` (`L340-341`):** `if not np.isfinite(top) or top <= 0: raise ValueError(...)` matches `encode`'s positive-finite 16-bit invariant (down to the smallest positive binary16 subnormal `0x0001` $\approx 5.96 \times 10^{-8}$ emitted for an all-zero matrix) and short-circuits `NaN` before `<= 0` so no `RuntimeWarning` fires under `-W error`.
- **`colscale` (`L349-350`):** `if not np.all(np.isfinite(c)) or np.any(c <= 0): raise ValueError(...)` mirrors `encode` (`L228`) across all `cols` entries.
- **`kept` (`L363-364`):** `if not np.all(np.isfinite(kept)): raise ValueError(...)` mirrors `encode` (`L240`) across all `rows * count_kept` entries while continuing to accept finite `±0.0`, negative, and subnormal kept weights.
- Confirmed `Format.read` is the sole `SQBP1` packed-file reader in `shape/`, and zero encoder/decoder/byte-layout or `.github/` files were touched.

### 2. Independent Executable Replay & Adversarial Verification
- **3-Mode Test Replay (`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`, `-B`, `-O -B`, `-B -W error`):**
  - `python3 <flags> shape/test_ballpack.py`: **`19/19 OK`** in all 3 modes (`0` warnings, `0` skips).
  - `python3 <flags> -m unittest discover -s shape -p 'test_*.py'`: **`75/75 OK`** in all 3 modes (`0` warnings, `0` skips).
- **Adversarial IEEE-754 Binary16 & Malformed-File Red-Team (`-B -W error`, `66/66` rejected with `ValueError`, `23/23` valid boundaries accepted, `0` warnings in `Format.read`):**
  - All `10` invalid binary16 bit patterns (`qNaN 0x7e00`, `sNaN 0x7d00`, `-qNaN 0xfe00`, `+Inf 0x7c00`, `-Inf 0xfc00`, `+0.0 0x0000`, `-0.0 0x8000`, `-subnormal 0x8001`, `-1.0 0xbc00`, `-max 0xfbff`) rejected cleanly on `top` and on first, middle, and last indices of `colscale` (`40/40`).
  - All `5` non-finite binary16 bit patterns (`qNaN`, `sNaN`, `-qNaN`, `+Inf`, `-Inf`) rejected cleanly on first, middle, and last entries of `kept` (`15/15`).
  - Multi-tensor second-matrix corruptions (`top = -0.0`, last `colscale = sNaN`, last `kept = -Inf`: `3/3`) and structural controls (`trailing_byte`, `truncated_1`, `flag=4/255`, duplicate/reversed/OOB `keep`, invalid UTF-8 matrix name: `8/8`) all raise `ValueError`.
  - All `23/23` valid extreme boundaries (`0x0001` `+subnormal` and `0x7bff` `+max` on `top`/`colscale`; `±0.0`, `-subnormal`, `±max` on `kept`) plus an all-zero-matrix encode/write/read/decode round-trip (`top = 0x0001`, bit-identical) pass cleanly.
- **Pre-Patch Reproduction & Diff-Line Mutation Strength (`-O -B`):**
  - Confirmed pre-patch `origin/main` fails the added `test_ballpack.py` assertions (`PRE_PATCH_BASELINE_FAILS_NEW_TEST=True`).
  - All **`11/11` (`100.0%`)** guard/boundary/BoolOp mutations across the 3 added checks (`if False:`, `or` $\to$ `and`, `<= 0` $\to$ `< 0`, dropping either disjunct on `top`/`colscale`, and `if False:` on `kept`) are killed by `test_a_bad_file_is_refused_with_one_kind_of_error`.
- **Static & Safety Hygiene (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** `PASS` on both `shape/ballpack.py` and `shape/test_ballpack.py` (`0` bare asserts, `0` leaks, `0` CRLF, `0` pycache, `0` safety findings).

### Non-Blocking Notes (Pre-Existing, Outside `#29`)
1. `Format.read` accepts degenerate `rows == 0` or `cols == 0` matrices (`0 % n == 0`, empty float slices pass `np.all`/`np.any` vacuously), whereas `encode` raises on empty arrays (`t.max()` on zero-size input). Completely pre-existing and outside `#29`'s float-validation scope.
2. Combining extreme individually valid positive floats from an external file (e.g. `top = 65504.0` with `colscale = 5.96e-8`) is legitimately accepted by `Format.read` and can overflow `float16` during `values()` casting (`L207`) at `decode()` time — inherent to `float16` range rather than a reader-validation bug.

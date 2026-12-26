The single-file regression in `tests/test_fcc_nine_bar.py` (+94/−0) at `8d5ca9bfadbd867d197bcef672a07c04a20a7c23` reproduces the nine-bar FCC construction faithfully while leaving the solver, benchmarks and certificates untouched.

Independent audit results at `8d5ca9bfadbd`:
- `48/48` isolated tests passed across all three Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), together with `verify.py` (60 cases, 8/8 controls) and the existing study verifier producing byte-identical certificates.
- `156/156` independent exact `Fraction`/`int` checks passed (322 including captured binary64 comparisons), reproducing all 36 reference entries, the exact weakest Kelvin stiffness $(35 - \sqrt{601})/624$, and the `(-3, 3, 3, 0, 0, 10)` kernel line when bar `01` is removed while all five trace-free modes stay positive.
- Static inspection found `0` bare `assert` statements across all six Python files and `0` host-path, credential or internal-reference leaks.

Two non-blocking test-hardening suggestions:
- `tests/test_fcc_nine_bar.py:44,75-79`: replacing `2*k` with `3*k` shifts the fixed-budget dilation ratio from `5253/5561` to `3849/4465` and still clears `< 1 - TOL`; pinning `self.assertAlmostEqual(DILATION @ c @ DILATION, 5253 / 5561, delta=TOL)` catches that mutation directly.
- `tests/test_fcc_nine_bar.py:19-27,69-73`: the `yz` coupling catches a displaced `yz` channel, whereas an `xy`/`xz` swap passes because those two uncoupled channels agree across all three fixtures; swapping `x` and `y` in coordinates and shifts and permuting both reference axes by `[1, 0, 2, 3, 5, 4]` separates them.

Scope stays strictly at small-strain, zero-wave-vector periodic pin-joint response; no GitHub status checks are configured here, and the named human sign-off in `README.md:75-80` remains separate from this technical approval.

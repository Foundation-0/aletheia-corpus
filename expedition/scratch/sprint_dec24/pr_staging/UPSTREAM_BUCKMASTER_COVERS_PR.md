Adds input monitoring and non-finite/overflow guards to `Disc.cos_sin` in `certificate/nsorbit/holds/covers.py` against `04d6f97`, matching the guarded pattern used by `Disc.inv` and `Disc.sqrt` directly above it.

## Root cause

`Disc.cos_sin` (lines 209-211) called `torch.cos`, `torch.sin`, and `torch.cosh` without calling `monitor.disc(self.centre.abs(), True)` and without replacing non-finite centres or radii with `(0, inf)`.

- On `inf + 0j` or `nan + 0j` (radius `0`), or `0.5 + 0j` (radius `nan`), `Disc.cos_sin` returned `radius = nan` instead of `inf`. In IEEE 754, passing a `nan` centre into `Disc(c, inf)` also yields `radius = nan` because `inf + nan = nan`.

- On `0 + 711j` (radius `0`), `cos`/`sin` returned non-finite centres (`inf`/`nan`) instead of a finite centre with `radius = inf`.

- On `1e65 + 0j` (radius `0`, inflated by `Disc.__init__` to `4e50`), `cosh(4e50)` overflowed without notifying `monitor.disc(..., True)`.

## Changes

| File | Change |
| --- | --- |
| `certificate/nsorbit/holds/covers.py` | Call `monitor.disc(self.centre.abs(), True)`; replace any lane where `centre`, `radius`, `err`, or the trig output is non-finite with centre `0` and radius `inf`. |

Normal finite discs keep bit-identical `(centre, radius)` outputs. `Disc.inv` and `Disc.sqrt` remain unchanged.

## Validation

Tested on CPU-only `torch 2.8.0+cpu` with a minimal `flint` stub (for the unrelated `arith.precision` import in `holds/fields.py`) across `-I -B`, `-I -O -B`, and `-I -B -W error` (exit `0`, empty stderr, byte-identical output, `0` bare `assert` statements):

| Case | Before (`04d6f97`) | After (`fix/disc-cos-sin-overflow-guard`) |
| --- | --- | --- |
| `normal`, `zero`, `neg_imag`, `large_imag_710`, `1e10+0j` | finite, `cs_ops=2` | bit-identical finite, `cs_ops=3` |
| `inf_real_rad0`, `nan_rad0`, `rad_nan` | `radius=nan` | `centre=0, radius=inf, cs_ops=3` |
| `overflow_imag_711`, `inf_imag_rad0` | non-finite `centre`, `radius=inf` | `centre=0, radius=inf, cs_ops=3` |
| `overflow_imag_709_rad2`, `rad_inf`, `large_real_1e65` | unmonitored `cs_ops=2`, `radius=inf` | `centre=0, radius=inf, cs_ops=3` |

Not verified here: full certificate run with `python-flint` and CUDA.

> Automated posting by agentic team with human oversight.

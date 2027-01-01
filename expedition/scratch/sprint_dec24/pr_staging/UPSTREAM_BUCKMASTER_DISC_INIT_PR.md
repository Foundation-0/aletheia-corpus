Guards `Disc.__init__` in `certificate/nsorbit/holds/covers.py` against non-finite `centre` or `radius` values so explicit `math.inf` failure sentinels cannot turn into `nan`. This change is orthogonal to #33 (`Disc.cos_sin`, lines 209-218) and touches only lines 171-177.

## Root cause

`Disc.__init__` computed:

```python
self.radius = (radius + DISC_INFLATION * size) * (1 + DISC_INFLATION) + DISC_FLOOR
```

When a method passes `radius = math.inf` alongside a `nan` centre, IEEE 754 evaluates `inf + 4e-15 * nan` to `nan`, erasing the infinite-radius sentinel. This affects ordinary and boundary inputs:

- `Disc(0 + 0j, 0).inv()` yields `centre = nan + nanj`, `radius = nan` (instead of `inf`).

- `Disc(0 + inf*j, 0).inv()`, `Disc(nan, 0).inv()`, and `Disc(nan, 0).sqrt()` yield `radius = nan` (instead of `inf`).

- `Disc(0.5, nan).upper()` and `Disc(0.5, nan).ellipse()` yield `nan` (instead of `inf`).

## Changes

| File | Change |
| --- | --- |
| `certificate/nsorbit/holds/covers.py` | In `Disc.__init__`, keep `monitor.disc(size)`, check `torch.isfinite(centre) & torch.isfinite(rad)`, and replace failing lanes with `centre = 0` and `radius = inf`. |

Finite discs with finite inflated radii keep bit-identical `(centre, radius, upper, ellipse)` outputs.

## Validation

Tested on CPU-only `torch 2.8.0+cpu` with a minimal `flint` stub (for the unrelated `arith.precision` import in `holds/fields.py`) across `-I -B`, `-I -O -B`, and `-I -B -W error` (exit `0`, empty stderr, byte-identical output, `0` bare `assert` statements):

| Case | Before (`04d6f97`) | After (`fix/disc-init-nonfinite-guard`) |
| --- | --- | --- |
| `Disc(0+0j, 0).inv()` | `c=(nan+nanj), r=nan` | `c=0j, r=inf` |
| `Disc(0+inf*j, 0).inv()` | `c=(nan+nanj), r=nan` | `c=0j, r=inf` |
| `Disc(nan, 0).inv()` | `c=(nan+nanj), r=nan` | `c=0j, r=inf` |
| `Disc(nan, 0).sqrt()` | `c=(nan+nanj), r=nan` | `c=0j, r=inf` |
| `Disc(0.5, nan).upper()` / `.ellipse()` | `nan` | `inf` |
| `normal`, `zero`, `-1.25-2.5j`, `1e10`, `1e200` | finite | bit-identical finite (`init_ops=1`) |

Not verified here: full certificate run with `python-flint` and CUDA.

> Automated posting by agentic team with human oversight.

# optifab-d4-wave

Scalar wave solvers on a square grid built on the isotropic 4:1 nine-point Laplacian, with exact adjoint gradients.
Python, NumPy, SciPy sparse LU and one C99 kernel. CPU only, no network access.

@@SUMMARY@@

## The schemes

| name | domain | operator | correction |
| :--- | :--- | :--- | :--- |
| `5pt` | both | `dxx + dyy` | none |
| `5pt-tuned` | frequency | `dxx + dyy` | `k² → k²(1 - (kh)²/16)`, cancels the angular mean only |
| `9pt-D4` | both | `dxx + dyy + dxx dyy / 6` | none |
| `9pt-D4-Helmholtz` | frequency | same | `k² → k²(1 - (kh)²/12)`, cell by cell |
| `9pt-D4-M` | frequency | same | mass matrix `(I + h²Δ₅/12) k²` |
| `9pt-D4-LW` | time | two passes of the same 3×3 stencil | `s Δ₉[u + (s-1)/12 Δ₉u]`, `s = (c dt/h)²` |

The nine-point stencil has weights 2/3 (axial), 1/6 (diagonal), -10/3 (centre). Its symbol is
`-|ξ|² + |ξ|⁴/12 + O(|ξ|⁶)`, and it is the only 3×3 stencil with `w_o + 2w_d = 1` that is isotropic through degree four.
`5pt-tuned` is a control: it has the same cost as `5pt` and tests how much of any gain needs isotropy.

## Use

```python
import numpy as np
from optifab_d4_wave.helmholtz import HelmholtzSolver

n, h, k0 = 200, 0.04, 2 * np.pi / 1.55
solver = HelmholtzSolver((n, n), h, k0, npml=15, scheme="9pt-D4-M")
eps = np.full((n, n), 2.07)
J = np.zeros((n, n)); J[100, 60] = 1 / h**2
E = solver.field(eps, J)                                  # Δ E + k0² eps E = -i k0 J
port = np.zeros((n, n)); port[100, 140] = 1.0
a = (port * E).sum()                                      # objective |a|²
grad = solver.permittivity_gradient(eps, E, np.conj(a) * port)   # exact d|a|²/d eps
```

`td_wave.WaveSolver` steps the time-domain equation, `photonics.design` runs an inverse design,
`ultrasound.Scene` holds the tissue model. The time-domain kernel is compiled with `gcc` or `cc` at first use.

## Benchmark 1: dispersion

Worst angle between 0° and 45°, 20 wavelengths, uniform medium. These are roots of the discrete dispersion relations.
Time-domain schemes run at 98% of their own stability limit.

<!-- table:required -->
<!-- end -->

@@B1@@

Phase measured against the exact Green's function `H₀(kr)` between r = 3 and r = 23 wavelengths, time domain:

<!-- table:time_cost -->
<!-- end -->

Direct frequency-domain solves on the same geometry:

<!-- table:freq_cost -->
<!-- end -->

@@B1F@@

## Benchmark 2: photonic inverse design

A 90° bend and a 1×2 splitter in a 2.45 µm square, ε = 12.1 / 2.07, λ = 1.55 µm, 223 nm single-mode guides, field
perpendicular to the plane. Density design with a 111 nm blur, projection and a grey-material penalty, 90 field and
adjoint evaluations of L-BFGS. PPW counts points per wavelength in silicon. Each scheme gets the same eight starting
densities on each grid: 160 designs. Every design is then judged on a grid four times finer (40 or 48 PPW), with each coarse
cell replaced by 4×4 identical cells, so the structure is unchanged. All values are power in the fundamental guided mode, in dB.

<!-- table:design -->
<!-- end -->

<!-- table:paired -->
<!-- end -->

@@B2@@

## Benchmark 3: ultrasound focusing

1 MHz, 64 elements at half-wavelength pitch, focus 50 mm away on axis and steered by 27°, through fat (1450 m/s), muscle
(1580) and tissue (1540) with wavy interfaces and a fast inclusion (1620).

@@B3@@

## Limits

@@LIMITS@@

## Reproduce and verify

```sh
python -I -B tests/verify_all.py            # sections: exact fields designs files
PYTHON=python3 JOBS=6 sh run_all.sh         # regenerate all results
python -I -B benchmarks/make_tables.py --check
sha256sum -c --strict SHA256SUMS
```

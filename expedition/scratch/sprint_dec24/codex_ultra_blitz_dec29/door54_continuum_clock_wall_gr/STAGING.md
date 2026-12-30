# Staging and replay

The eight-file payload is local. The suggested destination is a new subdirectory under `studies/entropic-madelung-equilibrium/analysis/` in continuum #103. Keep the standalone package separate from the older compiled Lean package there. The opening section of the report is the review note for #102, #104 and gravity #41. No remote comment, push or pull request was made.

## Allowlist

- `DOOR54_CONTINUUM_CLOCK_WALL_REPORT.md`
- `verify_door54_clock_wall.py`
- `R4.txt`
- `ClockWallObstructions.lean`
- `lakefile.toml`
- `lean-toolchain`
- `STAGING.md`
- `SHA256SUMS`

The manifest covers the other seven files. This working directory is outside a parent Git checkout. The local ignore file and the explicit allowlist exclude `continuum_ref/`, its nested gravity checkout, reference snapshots, development environment, scratch outputs and logs. The local ignore file itself is outside the payload. Do not copy a reference checkout into the receiving repository.

## CPU replay

With Python 3.13.18 and uv, a clean replay is

```sh
set -eu
export CUDA_VISIBLE_DEVICES=""
sha256sum -c SHA256SUMS
uv venv --python 3.13.18 .venv
uv pip install --python .venv/bin/python sympy==1.14.0 mpmath==1.3.0
P=.venv/bin/python
V=verify_door54_clock_wall.py
"$P" -I -B "$V" --expect DOOR54_CONTINUUM_CLOCK_WALL_REPORT.md > .venv/plain.txt
"$P" -I -O -B "$V" --expect R4.txt > .venv/optimized.txt
"$P" -I -B -W error "$V" --expect > .venv/strict.txt
for mode in plain optimized strict
do
    cmp R4.txt ".venv/$mode.txt"
done
```

The prepared environment in this workspace is `continuum_ref/.work/venv/bin/python`. The verifier reads only its optional expected-output file. Plain, optimized and warnings-as-errors stdout each had SHA-256 `7e176fbad3552089b0e473333cf3b3cf3885ffc03335142db5099cbfee3c2017`. An output mismatch or failed check exits nonzero. The three upstream comparison scripts were run separately with NumPy 2.3.5. Both #102 runs passed and the #104 run passed 36 of 36 checks.

## Adversarial checks

The following isolated edits were made in memory, one per test, under optimized Python. Each triggered an arithmetic failure. The edits are absent from the payload.

| Changed term | Detection |
|---|---|
| Stream sign in the shear equation | Scale variation |
| Clock pressure coefficient from 4/3 to 2 | Stress conservation |
| Charged response from 3H minus q to 3H plus q | Second radial derivative |
| Maxwell dipole mixing from 8 to 4 | Direct action contraction |
| Quadrupole denominator from 6r to 5r | Maximal graph equation |
| Double the forward shift while leaving its inverse fixed | Permutation check |
| Reverse the mass derivative term of magnetic Weyl curvature | Riemann component 0123 |
| Reverse the angular Ricci source | Null-frame Ricci tensor |
| Shell tangent from f/2 to f/3 | Ori first integral |

## Formal source status

`ClockWallObstructions.lean` is `uncompiled_source` targeting v4.37.1, with only `import Init`. The source and package metadata were inspected statically. Compilation and proof checking are reserved for the separate Lean pool. No proof-checker receipt for this source is included.

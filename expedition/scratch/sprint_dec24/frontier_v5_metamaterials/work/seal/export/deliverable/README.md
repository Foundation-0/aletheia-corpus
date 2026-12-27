# Braced kagome and triangular lattices

This package lets mechanics researchers check when changing bar widths preserves stiffness. It compares ideal pin joints, finite beams and cracked samples. It includes Lean proofs, a C++ solver and two independent Python checks.

[Findings](FINDINGS.md) gives the verdicts. [Audit details](AUDIT_FINDINGS.md) records failed assumptions, controls, numerical sensitivity and prior work. [Theorems](THEOREM_AND_LEAN_BLUEPRINT.md) gives the assumptions and maps the proofs to Lean.

## Check the supplied data

Run the commands from this directory. The audit uses the Python standard library. It needs no compiler or network. Start with Python 3.12 and GNU coreutils.

```sh
set -eu
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
python3 -I -B audit_verifier.py > "$tmp/receipt.json"
cmp audit_receipt.json "$tmp/receipt.json"
```

The audit reconstructs geometry, checks rational identities, brackets static buckling at the supplied phases and solves small fracture problems. It prints JSON to standard output. An optional filename selects another results file. A failed check exits nonzero.

## Regenerate the experiments

The reference run used Linux x86-64, CPython 3.12.16, NumPy 2.5.5, SciPy 1.18.1 and GCC 16.2.1. Use a Python environment with those packages available in isolated mode. No GPU is needed. The two numerical drivers each use a pool of three workers, in sequence.

```sh
python3 -I -B -c 'import numpy, scipy; print(numpy.__version__, scipy.__version__)'
g++ -std=c++20 -O3 -ffp-contract=off -Wall -Wextra -Werror lattice_solver.cpp -o "$tmp/solver"
python3 -I -B -W error solver_checks.py "$tmp/solver"
python3 -I -B independent_verifier.py results.json
python3 -I -B run_all.py
./parity.sh
```

`run_all.py` builds a temporary solver and checks freshly generated results. With `--write` it replaces `results.json` after the numerical verifier passes. The default leaves the supplied results untouched. The verifier takes the bundled results by default.

`parity.sh` runs each driver with `-I -B`, `-I -O -B` and `-I -B -W error` in a temporary copy. It compares stdout byte for byte, compares every regenerated data file and receipt to the supplied files, then prints [stdout hashes](parity.txt). Scientific library and compiler changes can affect the last digits and the order of fracture events.

For additional memory, arithmetic and bounds checks, use the same temporary directory.

```sh
g++ -std=c++20 -O1 -g -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS \
  -fsanitize=address,undefined,float-cast-overflow,float-divide-by-zero \
  -fno-sanitize-recover=all -fno-omit-frame-pointer lattice_solver.cpp -o "$tmp/checked"
python3 -I -B -W error solver_checks.py "$tmp/checked"
```

## Replay the proofs offline

The package pins Lean and Mathlib to 4.34.1. Use the installed toolchain and the built dependency checkouts matching `lean/lake-manifest.json`. Build products and dependency checkouts under `.lake` are outside the seal.

If the checkouts are absent, set `LEAN_PACKAGES` to an existing absolute path containing the matching built Lake packages. The following commands reuse them. The checker defaults to the local user installation, with a fallback to the executable on PATH.

```sh
(
  cd lean
  export LEAN_NUM_THREADS=2
  if [ ! -d .lake/packages/mathlib ]; then
    mkdir -p .lake/packages
    for pkg in Cli LeanSearchClient Qq aesop batteries importGraph mathlib plausible proofwidgets; do
      test -d "${LEAN_PACKAGES:?Set LEAN_PACKAGES}/$pkg"
      ln -s "$LEAN_PACKAGES/$pkg" ".lake/packages/$pkg"
    done
  fi
  lean --version
  lake --no-cache --old --wfail build
  ./check.sh > "$tmp/replay.txt"
  cmp replay.txt "$tmp/replay.txt"
)
sha256sum -c SHA256SUMS
```

`lean/check.sh` builds the module again with warnings treated as errors, checks the printed axiom set for each theorem and runs `leanchecker --fresh`. The saved [replay](lean/replay.txt) covers the algebra. Numerical results have separate tests.

## Data conventions

- `bloch.py` computes area, periodic beam stiffness and a sampled static buckling load. `phase` stores the compression axis and fractional reciprocal coordinates. `E_HS` stores a ratio to the continuum bound.

- `kfield.py` applies a linear opening field at the patch rim. The raw K values in `cells` use unit strength and unit backbone spacing. The printed table divides by area fraction. `K_two` uses a member midpoint criterion.

- `geom.py` prepares finite specimens and checks grip displacements. The C++ solver reports element breaks. The specimen field `E` is a first-step secant, and `sea` is normalised external work per specimen area.

- `independent_verifier.py` uses a separate periodic frame assembly and finite cracks. `audit_verifier.py` imports neither numerical implementation. The JSON receipt identifies the exact input by SHA-256.

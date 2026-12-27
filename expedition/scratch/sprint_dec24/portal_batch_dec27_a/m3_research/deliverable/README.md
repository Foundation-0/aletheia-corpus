# Divisor towers and matrix bounds

This package gives researchers proofs and reproducible arithmetic for a sharp rational point bound and two finite ranges of matrix inequalities. [Findings](FINDINGS.md) lists the results and remaining questions.

## Run the checks

Use Python 3.10 or later and a Lean 4 installation with leanchecker. The tested Lean version is 4.37.1. The Python programs need only the standard library. Run these commands in this directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B run_all.py
```

The runner checks the inventory, then executes both verifiers in isolated mode, with optimisation, and with warnings treated as errors. It disables GPU visibility and runs the checks in sequence. It also runs the local apros checker if installed. A missing prose checker is reported separately.

The runner compiles [the Lean certificate](HighDimDivisorTower.lean) in a temporary directory and requests fresh kernel replay. It prefers the executables in `$HOME/.local/bin`. The replay includes imports and can take a minute. To run Lean alone from a clean copy, use

```sh
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=2
lean -j2 -o HighDimDivisorTower.olean HighDimDivisorTower.lean
LEAN_PATH=. "$HOME/.local/bin/leanchecker" --fresh -v HighDimDivisorTower
```

## What the checks establish

[The divisor argument](divisor_tower.md) proves splitting, ramification, the basis of sections and field generation. [The Python verifier](verify_divisor_tower.py) tests 360 rational cases and 144 extensions above the second tower. It compares Hurwitz with a gap count and checks the finite inequalities, including Theorem 4.4.

Lean proves the genus formula from the local recursion, the counting implication from the vanishing order inequality, the degree estimates and the arbitrary cap witness. It uses the usual Lean core axioms. The construction of curves, Riemann–Roch and the input genus of the base tower are outside the formalisation.

[The 26 statements](open_conjectures_triage.md) link to their definitions at the source revision. [The matrix proof](matrix_bounds.md) explains why the bounds cover every lift at the indicated sizes. [Its separate verifier](verify_conjecture_strike.py) counts minors over a finite field and certifies real inequalities by rational intervals. It shares no code with the divisor calculation.

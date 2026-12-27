# Exact certificates for nonlinear systems with switches

Engineers and mathematicians can use this study to check safety and reward claims about three small models. A Python compiler reads equations from JSON. Two separate programs verify its certificates with integers and fractions.

The examples are a reactor, a grid inverter and a lake. Each has a switch that can trip once. Each simplified model accepts a parameter value where the full model breaks a safety limit.

## Reproduce the study

From this directory, run the Python checks with a recent Python 3 interpreter on a system with `fork`. They use only the standard library.

```sh
python3 -I -B run_all.py
python3 -I -O -B run_all.py
python3 -I -B -W error run_all.py
sha256sum -c SHA256SUMS
```

Each run rebuilds all three certificates and compares the bytes with the shipped files. Both verifiers check all 264 obligations. The second verifier also tries 48 changes beyond the 52 archived tests. The runner includes a 60 second time limit intended for a machine with 16 hardware threads.

## Check the proofs

The Lean project pins Lean and Mathlib 4.34.1. With Elan installed, fetch the pinned dependencies and check the proofs as follows.

```sh
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
./check.sh
```

The script compiles `UniversalCert.lean` with two threads, checks the axioms of each theorem and runs `leanchecker --fresh`. It can also use an existing `LEAN_PATH` for the pinned dependencies. Fresh replay checks the imported declarations too and can take several minutes.

## Read the evidence

- [Findings](FINDINGS.md) gives the brackets, gains and ceilings. The audit report documents the repairs and mutation tests.
- [Proof guide](THEOREM_AND_LEAN_BLUEPRINT.md) explains how the certificate checks supply the hypotheses in [the Lean source](lean/UniversalCert.lean).
- `specs/` contains the equations, safety limits, controls and tasks. `certs/` contains the three bundles and the archived test results.

- `universal_cert_compiler.py` proposes tubes and ceilings. `independent_verifier.py` checks them with interval derivatives and polynomial residuals. The second verifier uses reverse differentiation, direct series and a separate box coverage test.
- `theorem_checks.py` exercises arithmetic boundaries, control limits and examples where a certificate can be inconclusive.

## Scope

A tube gives lower and upper bounds on each state throughout a time step. The three bundles use fifth degree polynomials, constant uncertain parameters and state feedback. Formulas may use arithmetic, nonnegative integer powers, exponentials, sines and cosines. The audit accepts elementary arguments in the interval from -8 to 8.

For a new specification in the same format, place `system.json` in a separate directory called `inputs`. The compiler can then propose a bundle.

```sh
mkdir -p outputs
python3 -I -B universal_cert_compiler.py inputs/system.json --out outputs/system.cert.json
python3 -I -B independent_verifier.py --specs inputs --certs outputs --skip-controls
```

The second command reads pairs with matching names from the indicated directories. The additional audit suite expects the three study bundles and the archived mutation inventory.

Failure to find a certificate leaves safety undecided. The models use chosen constants and have no validation against measured data. Lean proves general implications. The Python checks of the particular JSON files remain outside the Lean kernel.

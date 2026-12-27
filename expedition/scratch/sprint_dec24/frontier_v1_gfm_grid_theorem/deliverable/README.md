# Current-limited grid-forming inverters

This package lets grid researchers check a local inverter controller against faults and line outages. It includes a regional proof for an algebraic network, two certificate calculations and a comparison with droop and dispatchable virtual oscillator control (dVOC).

At the current limit, each inverter removes the outward part of its current drive. It also uses the size of that correction to reduce its angle command. Adding a terminal voltage filter materially changed recovery in simulations with dynamic lines. The proof of convergence covers the unfiltered algebraic model.

## Reproduce the results

Run these commands from this directory. The reference environment used Linux on 16 logical CPUs, Python 3.12.16, NumPy 2.5.5, SymPy 1.14.0 and GCC 16.2.1. The scripts need no GPU or network connection.

```sh
sha256sum -c SHA256SUMS
python3 -I -B run_all.py
```

The default run compiles the C kernel in a temporary directory. It checks 46 certificates, 196 trajectories and 40 negative controls. It compares four controller settings on the same 160 algebraic and 64 dynamic cases, repeats selected cases at half the step size and runs focused fault and reconnection tests.

The following commands run separate checks. The first needs Lean 4.37.1 with `leanchecker` on the search path. The second includes clearing times, loading sweeps, extra controller settings, power loads and clock errors. Both can take longer than the default run.

```sh
python3 -I -B run_all.py --lean
python3 -I -B run_all.py --extended
```

The runner checks the manifest and compares numerical summaries with `results.json`, `adversarial_results.json` and, in the longer run, `extended_results.json`. It removes temporary files on exit. Floating point comparisons use the recorded output precision. Differences in compilers or numerical libraries may change results near a threshold.

## Reading a pass

Each case begins at a feasible dispatch. A balanced fault starts at 0.1 s. Clearing removes the fault and opens one or two lines while keeping the network connected. The four networks are a triangle and modified 9, 14 and 39 bus examples. Loads are impedances in the main comparison. Charging shunts stay connected when lines open.

The algebraic model observes 5 s after clearing. The electromagnetic transient model observes 2.5 s. At 2 ms sample intervals, a recovered case has internal frequency spread below 0.02 Hz over the final second and every terminal voltage within 0.1 per unit of its initial magnitude over the final half second.

Survival also requires at most $\pi$ radians of change in each unwrapped pairwise internal angle difference and a measured peak current ratio no higher than $1+10^{-9}$. The peak includes every integration step. These tests can miss excursions between samples. The angle threshold is a proxy for loss of synchronism.

Settling time uses the first sample after the last post-clear excursion above 0.1 Hz spread or 0.1 per unit voltage error. It is zero when there is no excursion. The median includes only survivors. A finite observation window cannot establish convergence.

The focused checks include a fivefold spread in ratings and doubled line reactance at line reactance to resistance ratios of 0.25 and 100. Each short lasts 300 ms. One branch opens at clearing and recloses 200 ms later. The separate 9 bus load step starts at 0.60 and first fails the voltage test at 0.98 on the sampled grid.

## Inspect the evidence


- `FINDINGS.md` gives the comparison and the limits of the result.

- `THEOREM_AND_LEAN_BLUEPRINT.md` derives the equations, proof and counterexamples. `GFMTheorem.lean` checks the rational algebra.

- `certificates.json` stores raw network data, terminal matrices, setpoints and witnesses. `find_certificates.py` searches for candidates. Search failure leaves stability undecided.

- `certificate.py` assembles the inequalities. `independent_verifier.py` imports no project code. It reconstructs the plant and quadratic form, tests the raw derivative and checks trajectory samples.

- `grid.py`, `gfm_kernel.c` and `benchmark.py` define the cases and the common numerical plant. `adversarial.py` tests the limits of the model. `negative_controls.py` tries to make the checkers accept invalid evidence.

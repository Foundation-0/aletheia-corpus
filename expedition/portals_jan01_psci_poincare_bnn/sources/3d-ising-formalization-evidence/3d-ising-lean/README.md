# The three-dimensional Ising model in Lean 4

This repository contains formalizations of two papers by Jinzheng Li, Yuqi Li, Yidi Qi and Hao-Yu Sun. Start with the [theorem index](THEOREMS.md) for the **20 comparator targets**. Each row links a statement to its proof and lists the relevant hypotheses. The [reading guide](Challenges/README.md) introduces both challenges. The [definition index](Challenges/DEFINITIONS.md) links all 165 named definitions, abbreviations and instances to the results that use them.

| Paper | Read the ten statements | Explore the proofs | Run separately |
| --- | --- | --- | --- |
| I · [Differential Transcendence and Non-Holonomicity of the Three-Dimensional Ising Model](https://arxiv.org/abs/2612.02396v1) | [Paper I](Challenges/PaperI.lean#L713) | [Proof guide](Ising/PaperI/README.md) | [Paper I profile](Verification/paper-I.json) |
| II · *An exact solution to the three-dimensional Ising model: the arithmetic construction* | [Paper II](Challenges/PaperII.lean#L488) | [Proof guide](Ising/PaperII/README.md) | [Paper II profile](Verification/paper-II.json) |

Paper I proves regularity of the individual transverse slices up to the order just before the first cyclotomic pole of their sum. It also treats the low-temperature limit and the thermodynamic functions. The isotropic non-holonomicity theorem concerns the **partition functions per site**. The paper leaves D-finiteness of the isotropic pressures open.

Paper II traces each coefficient back to a single periodic cube and recovers the pressure from Taylor or interval data. The pressure expansion and uniform truncation bound apply for every real magnetic field. The two formulas for the **specific-heat exponent** assume the one-sided power law (8.10). The critical temperature bounds, fixed-step error estimate, smoothness of the high-temperature pressure and convergence at fixed index hold without this assumption. See [specific heat and the order of limits](THEOREMS.md#specific-heat).

## Find a file

| Path | Contents |
| --- | --- |
| [`Ising.lean`](Ising.lean) · [`Ising/`](Ising/README.md) | The full proof library. Its [shared modules](Ising/Shared/README.md) serve both papers. |
| [`Challenges/`](Challenges/) | Two independent files, each importing only Mathlib. Each contains ten `sorry` placeholders to mark the propositions for comparison. The proof library imports neither file. |
| [`Verification/`](Verification/README.md) | Generated statements, proof imports and per-paper profiles. The [combined profile](comparator.json) selects both sets of ten. |
| [`tools/`](tools/) | Reproduce the comparison inputs and check the library structure, statements and axioms. |

Use the [module map](Ising/MODULES.md) to find a file by the name used in a draft or a proof comment. The Lean namespaces remain `Ising3D` and `IsingGalois`.

## Build the library

Use Git, [elan](https://github.com/leanprover/elan) and Python 3.9 or later. Run these commands from the repository root. The [toolchain](lean-toolchain) pins Lean `4.37.0-rc1`. The [manifest](lake-manifest.json) pins Mathlib at `e62b985f6c61653ebb17cb81d85565022fb1103d` and fixes the transitive dependencies.

```sh
python3 -I tools/check.py
lake exe cache get
LEAN_NUM_THREADS=2 lake build
```

The default build elaborates both papers. To use the full library, write `import Ising`. For one paper, use `import Ising.PaperI` or `import Ising.PaperII`. Each pulls in its own shared dependencies.

To build just the selected proof imports and inspect the axioms of the 20 results, run

```sh
LEAN_NUM_THREADS=2 lake build Verification.Proofs
python3 -I tools/check.py --axioms
```

The Python source checks use the standard library. The axiom check additionally calls Lean and allows only `propext`, `Classical.choice` and `Quot.sound`.

## Run the comparator

Use **a fresh copy with no `.lake` directory** for each comparator invocation. Run as an unprivileged Linux user with Git, elan and a working `bwrap`. Keep the pinned manifest in place and let the comparator resolve its own dependencies.

```sh
LEAN_NUM_THREADS=2 lake comparator --config comparator.json --json > ../ising-report.json
```

Require exit code zero, `sandboxed = true` and `judgement = "accepted"`. Check the configuration against the selected profile and require success at every stage, including the Lean default kernel. The initial build can take considerable time. The JSON report is written at the end.

The [verification guide](Verification/README.md) covers the two separate profiles and how to reproduce the modular inputs. See `lake help comparator` for trust assumptions. Reading the statements against the papers remains a separate task.

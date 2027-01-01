# Paper I · Differential transcendence and non-holonomicity

[Library](../README.md) · [Shared results](../Shared/README.md) · [Module map](../MODULES.md)

[Paper](https://arxiv.org/pdf/2612.02396v1) · [Standalone statements](../../Challenges/PaperI.lean#L713) · [Theorem index](../../THEOREMS.md#paper-i) · [All imports](../PaperI.lean)

Use `import Ising.PaperI`. The entry includes the shared mathematics needed by this paper. Its declarations use the namespace `Ising3D`.

## Reading order

1. **Anisotropic high temperature.** Start with [the mixed-jet obstruction](Anisotropic/Functions/DifferentialTranscendence.lean#L152), [specialization at a transcendental parameter](../Shared/Consequences/DifferentialEquations/Specialization.lean#L121) and [the individual slices and first cyclotomic pole](Anisotropic/Functions/CyclotomicPole.lean#L19).
2. **Low temperature.** Follow the [formal series](../Shared/LowTemperature/Expansion/FormalObstruction.lean#L19) to the [locally uniform limit of normalized logarithms](LowTemperature/ThermodynamicFunctions.lean#L19) and [differential transcendence of the thermodynamic functions](LowTemperature/ThermodynamicFunctions.lean#L58). The last result includes the physical transverse response and uses a slit domain for the full pressure and partition function.
3. **Isotropic functions.** Read the [infinite-dimensional derivative span](../Shared/Isotropic/Partition/PartitionSpan.lean#L111) and [algebraic independence of jets](Isotropic/Independence/IndependenceAndTranscendence.lean#L354). The non-holonomicity result here concerns partition functions per site.
4. **Arithmetic input.** See the [growth theorem](../Shared/Theta/Growth/GrowthTheorem.lean#L28) and [transcendence over the meromorphic field](Isotropic/Independence/IndependenceAndTranscendence.lean#L317).

The paper entry also contains [the exponential of the pressure series](../PaperI.lean#L32) and [the partition series](../PaperI.lean#L47). The comparator selection is listed in the [ten-target profile](../../Verification/paper-I.json).

## Topics

This folder contains 190 supporting modules. The links below open each topic and its subfolders.

| Topic | Files | Contents |
| --- | ---: | --- |
| [Anisotropic](Anisotropic/) | 47 | Analytic functions, graph bounds, comparison trees and the strip resolvent. [Comparison Trees](Anisotropic/ComparisonTrees/) · [Functions](Anisotropic/Functions/) · [Resolvent](Anisotropic/Resolvent/) · [Transfer](Anisotropic/Transfer/) |
| [Low Temperature](LowTemperature/) | 9 | Thermodynamic limits, transverse derivatives, planar estimates and jet independence. [Jet](LowTemperature/Jet.lean) · [Main](LowTemperature/Main.lean) · [Minor](LowTemperature/Minor.lean) · [Planar](LowTemperature/Planar.lean) · [Planar Geom](LowTemperature/PlanarGeom.lean) · [Slice](LowTemperature/Slice.lean) · [Thermodynamic Functions](LowTemperature/ThermodynamicFunctions.lean) · [Uniform](LowTemperature/Uniform.lean) · [Uniform Log](LowTemperature/UniformLog.lean) |
| [Isotropic](Isotropic/) | 41 | Theta fields, the proofs of independence and meromorphic transcendence. [Independence](Isotropic/Independence/) · [Series](Isotropic/Series/) · [Theta Fields](Isotropic/ThetaFields/) |
| [Arithmetic](Arithmetic/) | 54 | Algebraization, local fields, ramification and the Mahler measure. [Algebraization](Arithmetic/Algebraization/) · [Local Fields](Arithmetic/LocalFields/) · [Mahler Measure](Arithmetic/MahlerMeasure/) · [Ramification](Arithmetic/Ramification/) |
| [Complex Analysis](ComplexAnalysis/) | 39 | Covering surfaces, Green functions and their symmetry. [Coverings](ComplexAnalysis/Coverings/) · [Green Functions](ComplexAnalysis/GreenFunctions/) · [Symmetry](ComplexAnalysis/Symmetry/) |

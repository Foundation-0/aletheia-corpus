# Shared results

[Library](../README.md) · [Module map](../MODULES.md)

The two paper entries reach every file here. A shared module can hold a main theorem of one paper as well as lemmas needed in the other. The [Paper I guide](../PaperI/README.md) and [Paper II guide](../PaperII/README.md) follow the order of the results.

## Useful starting points

- For the underlying objects, see the [finite-volume Gibbs model](Foundations/GibbsModel.lean) and the [pressure series](Foundations/PressureSeries.lean).
- For the singularities behind the differential obstruction, see [the first pole](Anisotropic/Poles/FirstPole.lean) and [specialization](Consequences/DifferentialEquations/Specialization.lean).
- For the low-temperature theorem, read the [formal](LowTemperature/Expansion/FormalObstruction.lean) and [analytic](LowTemperature/Analysis/AnalyticObstruction.lean) arguments separately.
- For the isotropic results, see [the partition-function span](Isotropic/Partition/PartitionSpan.lean) and [growth of the Hasse jets](Theta/Growth/GrowthTheorem.lean).

## Topics

This folder contains 1,097 supporting modules. The links below open each topic and its subfolders.

| Topic | Files | Contents |
| --- | ---: | --- |
| [Foundations](Foundations/) | 12 | Definitions of the cubic model, couplings, pressure and critical point. [Approx Additive](Foundations/ApproxAdditive.lean) · [Axis Rotation](Foundations/AxisRotation.lean) · [Bond Covariance](Foundations/BondCovariance.lean) · [Bonds Density](Foundations/BondsDensity.lean) · [Box Split](Foundations/BoxSplit.lean) · [Collected Results](Foundations/CollectedResults.lean) · [Critical Point](Foundations/CriticalPoint.lean) · [Energy Shells](Foundations/EnergyShells.lean) · [Gibbs Model](Foundations/GibbsModel.lean) · [Prelude](Foundations/Prelude.lean) · [Pressure Series](Foundations/PressureSeries.lean) · [Shift Invariance](Foundations/ShiftInvariance.lean) |
| [Lattice](Lattice/) | 131 | Finite graphs, random currents, Gibbs measures, tori and lattice periods. [Clusters](Lattice/Clusters/) · [Coefficients](Lattice/Coefficients/) · [Current Response](Lattice/CurrentResponse/) · [Currents](Lattice/Currents/) · [Determinants](Lattice/Determinants/) · [Gibbs States](Lattice/GibbsStates/) · [Graphs](Lattice/Graphs/) · [Periodic Boxes](Lattice/PeriodicBoxes/) · [Periods](Lattice/Periods/) · [Series](Lattice/Series/) · [Site Fields](Lattice/SiteFields/) · [Site Insertion](Lattice/SiteInsertion/) |
| [Pressure](Pressure/) | 94 | Existence, convergence, curvature and boundary values of the pressure. [Anisotropic](Pressure/Anisotropic/) · [Boundary Series](Pressure/BoundarySeries/) · [Coercivity](Pressure/Coercivity/) · [Convergence](Pressure/Convergence/) · [Curvature](Pressure/Curvature/) · [Lee–Yang](Pressure/LeeYang/) · [Selection](Pressure/Selection/) · [Zero Field](Pressure/ZeroField/) |
| [Criticality](Criticality/) | 107 | Infrared bounds, susceptibility and the onset of magnetization. [Boundary Conditions](Criticality/BoundaryConditions/) · [Bubble Divergence](Criticality/BubbleDivergence/) · [Infrared Bounds](Criticality/InfraredBounds/) · [Magnetization](Criticality/Magnetization/) · [Magnetization Germ](Criticality/MagnetizationGerm/) · [Mean Field](Criticality/MeanField/) · [Peierls](Criticality/Peierls/) · [Plus States](Criticality/PlusStates/) · [Susceptibility](Criticality/Susceptibility/) · [Walk Bounds](Criticality/WalkBounds/) |
| [Analyticity](Analyticity/) | 49 | Subcritical analyticity via block dynamics and polymer estimates. [Block Dynamics](Analyticity/BlockDynamics/) · [Polymers](Analyticity/Polymers/) · [Pressure](Analyticity/Pressure/) |
| [High Field](HighField/) | 98 | The lattice gas, cavity equation, virial expansion and high-field operators. [Block Trees](HighField/BlockTrees/) · [Cavity](HighField/Cavity/) · [Lattice Gas](HighField/LatticeGas/) · [Operator](HighField/Operator/) · [Scalar](HighField/Scalar/) · [Virial](HighField/Virial/) |
| [Magnetic Field](MagneticField/) | 28 | General couplings, the planar model and the isotropic specialization. [General](MagneticField/General/) · [Isotropic](MagneticField/Isotropic/) · [Planar](MagneticField/Planar/) |
| [Anisotropic](Anisotropic/) | 72 | Directional series, poles and obstructions to algebraic differential equations. [Differential Equations](Anisotropic/DifferentialEquations/) · [Domain](Anisotropic/Domain/) · [Normal Forms](Anisotropic/NormalForms/) · [Poles](Anisotropic/Poles/) · [Rays](Anisotropic/Rays/) · [Reduction](Anisotropic/Reduction/) |
| [Low Temperature](LowTemperature/) | 68 | Formal series, convergence on a polydisc and derivative obstructions. [Analysis](LowTemperature/Analysis/) · [Differential Equations](LowTemperature/DifferentialEquations/) · [Expansion](LowTemperature/Expansion/) · [Extensions](LowTemperature/Extensions/) · [Polymer Expansion](LowTemperature/PolymerExpansion/) |
| [Isotropic](Isotropic/) | 35 | Partition functions, jet extraction and reduction modulo two. [Coupling](Isotropic/Coupling/) · [Extraction](Isotropic/Extraction/) · [Lemmas](Isotropic/Lemmas/) · [Partition](Isotropic/Partition/) |
| [Strips](Strips/) | 61 | Transfer matrices, slices and the enumeration of paths. [Bonds](Strips/Bonds/) · [Constant Terms](Strips/ConstantTerms/) · [Leading Coefficients](Strips/LeadingCoefficients/) · [Path Identity](Strips/PathIdentity/) · [Slices](Strips/Slices/) |
| [Analysis](Analysis/) | 25 | Power series, radii of convergence and analytic continuation. [Convergence](Analysis/Convergence/) · [Power Series](Analysis/PowerSeries/) |
| [Differential Equations](DifferentialEquations/) | 100 | Linear equations, P-recursiveness, regular singularities and arithmetic bounds. [André–Chudnovsky–Katz](DifferentialEquations/AndreChudnovskyKatz/) · [Chudnovsky](DifferentialEquations/Chudnovsky/) · [Constant Terms](DifferentialEquations/ConstantTerms/) · [Frobenius](DifferentialEquations/Frobenius/) · [Linear](DifferentialEquations/Linear/) · [Reflection](DifferentialEquations/Reflection/) |
| [Arithmetic](Arithmetic/) | 56 | Integrality, algebraic independence and transcendence over meromorphic fields. [Algebraization](Arithmetic/Algebraization/) · [Independence](Arithmetic/Independence/) · [Integrality](Arithmetic/Integrality/) · [Meromorphic Functions](Arithmetic/MeromorphicFunctions/) · [Transcendence](Arithmetic/Transcendence/) |
| [Theta](Theta/) | 70 | Theta fields in characteristic two, Hasse derivatives, valuations and growth. [Characteristic Two](Theta/CharacteristicTwo/) · [Galois](Theta/Galois/) · [Growth](Theta/Growth/) · [Hasse Derivatives](Theta/HasseDerivatives/) · [Integrality](Theta/Integrality/) · [Poles](Theta/Poles/) · [Products](Theta/Products/) · [Series](Theta/Series/) · [Valuations](Theta/Valuations/) |
| [Modular Forms](ModularForms/) | 16 | Ramanujan’s system and the level-six period calculation. [Level Six](ModularForms/LevelSix/) · [Ramanujan](ModularForms/Ramanujan/) |
| [Closed Forms](ClosedForms/) | 33 | Criteria excluding classes of closed forms. [Criteria](ClosedForms/Criteria/) · [Onsager](ClosedForms/Onsager/) |
| [Consequences](Consequences/) | 42 | Deductions in the notation of earlier drafts, including specializations. [Arithmetic](Consequences/Arithmetic/) · [Correlations](Consequences/Correlations/) · [Differential Equations](Consequences/DifferentialEquations/) |

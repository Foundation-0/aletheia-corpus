# S1 | What survives when the hypotheses change?

**Source snapshot** `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`. Read-only analysis of `repo/`. In citations **N/** expands to `src/New/`, **T/** to `src/Theorems/`, **D/** to `src/Definitions/`. Lines count from 1. A name without namespace next to a file is the spelling there. Lines tagged as proposals are deductions in this report. Neither a conjecture's traditional name nor a proposed Lean signature certifies a proof.

**Central finding.** The most accessible new target is finiteness for variable exponents and a moving set of exceptional primes (§3.1). The largest geometric opportunity is a uniform algebraic obstruction for six distance constraints (§3.2). The prior run checked the shorter overlap theorem in §3.3.

## 1. Architecture and Law-3 trust audit

### Scope, evidence and actual DAG

The two counts in the request include the export layer. There are **17** New directories, **14** outside Seed, WittVanishing and Zeta, **18** units including Theorems. The prior audit parsed the 2,511 Lean files under src/, checked a topological ordering of their local imports and reconciled the 840 New files and 65 Theorems files below. There are 46 Definitions files, all imported by Statements.lean:2–47. T/All.lean:1–37 includes Sanity and Examples. Check.lean:1–4 also imports two Extras entry points.

The prior audit matched **287 distinct** `def X : Prop` declarations to same-named `Theorems.X` sources, `Statements.X.proof := @Theorems.X` wrappers and corresponding axiom probes (Check.lean:15–1692, see ledger). All 292 expected axiom messages list exactly `propext, Classical.choice, Quot.sound`. Five probes at the end are axiom-only. This is a **source audit**, including signatures and selected proof paths. It does not rerun the full kernel build or prove independence of the implementation. The earlier workspace receipt `../LOCAL_LEAN_VERIFY_RECEIPT.md:6–19` covers only selected targets. The prior run separately elaborated the complete §3.3 code against cached modules in a temporary directory and ran its axiom probe. This synthesis reuses its saved tables and proof. The tier judgments are semantic assessments, not kernel certificates.

A directory name is too coarse for a literal DAG. The unique nonsingleton strongly connected component in the directory projection is **{Shimura, Period}**. Contract it for a DAG, or retain the file IDs below. Period imports earlier Shimura infrastructure, e.g. N/Period/AlgebraicPoint/Coordinates.lean:1–3. Later N/Shimura/ZilberPink/Main.lean:3 imports Period.Main. No file-level cycle occurs. Each number below counts direct cross-group import occurrences. Import reachability is an upper bound on proof dependencies.

```text
                       Foundations      Seed
                            ↘            ↙
                               Model
                                 ↓
                                ModP
                                 ↓
                                Lift
                       ↙                  ↘
                WittVanishing             Zeta
                      ↓                     ↓
                    Vojta         early Shimura → Period
                  ↙      ↘              ↑           ↓
            Abelian     GeneralType ────┘     late Shimura
                           ↓                      ↓
                        Faltings              Mixed / Extras
                           ↓
                         Curves
```

This drawing selects paths. In particular Abelian also enters early Shimura, Corollaries takes three inputs, and Mixed and Extras have separate inputs. The tables give every edge. Theorems exports across the branches. Extras enters Check directly.

Consumer | Files | Direct input groups with import counts
---|---:|---
Definitions | 46 | Mathlib only
Lib | 1560 | Definitions (49)
Foundations | 33 | Lib (22)
Seed | 33 | Lib (22)
Model | 61 | Foundations (9), Lib (42), Seed (3)
ModP | 49 | Foundations (7), Lib (27), Model (2)
Lift | 35 | Foundations (3), Lib (6), ModP (14), Model (8)
WittVanishing | 58 | Foundations (3), Lib (42), Lift (4), ModP (5), Model (4)
Zeta | 41 | Lib (17), Lift (8), ModP (3)
Vojta | 58 | Lib (80), WittVanishing (7)
Abelian | 16 | Lib (34), Vojta (2)
GeneralType | 31 | Definitions (3), Lib (58), Vojta (2)
Faltings | 13 | GeneralType (5), Lib (26)
Curves | 65 | Definitions (1), Faltings (1), Lib (164), Vojta (2)
Corollaries | 79 | GeneralType (1), Lib (108), Vojta (9), WittVanishing (8)
Shimura | 84 | Abelian (1), Definitions (3), GeneralType (1), Lib (196), Period (1), WittVanishing (1)
Period | 145 | Lib (265), Shimura (24), Zeta (1)
Mixed | 35 | Definitions (1), GeneralType (3), Lib (53), Period (2), Shimura (13)
Extras | 4 | Lib (3), Period (3), Shimura (2)
Theorems | 65 | Abelian (3), Corollaries (15), Curves (4), Definitions (16), Faltings (4), GeneralType (5), Lib (30), Mixed (1), Shimura (2), Vojta (6), Zeta (3)

<details><summary>Exact cross-directory import witnesses, excluding base libraries. Arrows point from consumer to import.</summary>

```text
src/New/Abelian/ThetaBound/Main.lean:2 → New.Vojta.Inequality.LogJacobianBound
src/New/Abelian/ThetaBound/Szpiro.lean:2 → New.Vojta.Inequality.Projective
src/New/Corollaries/FourTerm/Main.lean:5 → New.GeneralType.BigPairs.Main
src/New/Corollaries/FieldCount/RelativeMinimum.lean:4 → New.Vojta.RootVelocity.Main
src/New/Corollaries/FieldCount/RigidPoints.lean:2 → New.Vojta.TangentVectors.OffHypersurfaces
src/New/Corollaries/ManyTermAbc/Enlarge.lean:3 → New.Vojta.TangentVectors.Main
src/New/Corollaries/Serre/Explicit.lean:1 → New.Vojta.Abc.SlopeTwo
src/New/Corollaries/Subspace/AuxiliaryParameters.lean:1 → New.Vojta.TangentVectors.Jet.Elimination
src/New/Corollaries/Subspace/AuxiliaryPolynomial.lean:3 → New.Vojta.AuxiliaryPolynomial.SiegelLemma
src/New/Corollaries/SumProduct/FewUnits.lean:4 → New.Vojta.Inequality.LogJacobianBound
src/New/Corollaries/Szpiro.lean:3 → New.Vojta.Abc.Rational
src/New/Corollaries/Szpiro.lean:4 → New.Vojta.RelativeAbc
src/New/Corollaries/ManyTermAbc/Main.lean:1 → New.WittVanishing.Interpolant.Subrings
src/New/Corollaries/Mordell/Height.lean:1 → New.WittVanishing.Atlas.OrderWithModulus
src/New/Corollaries/Mordell/Height.lean:6 → New.WittVanishing.Main
src/New/Corollaries/Mordell/VanishingChain.lean:2 → New.WittVanishing.Main
src/New/Corollaries/PowerSum/InjectivePolynomial.lean:1 → New.WittVanishing.Interpolant.Subrings
src/New/Corollaries/PowerSum/LargeIndex.lean:3 → New.WittVanishing.Interpolant.Subrings
src/New/Corollaries/Subspace/BoxInequality.lean:6 → New.WittVanishing.Main
src/New/Corollaries/Subspace/IntegralSlopes.lean:1 → New.WittVanishing.Main
src/New/Curves/Shafarevich/Main.lean:5 → New.Faltings.Shafarevich.GeneralType.GaloisDescent
src/New/Curves/CanonicalClass/Frame/Existence.lean:9 → New.Vojta.Derivations.Main
src/New/Curves/SharpMordell/PointedCurve/HeightBound/Main.lean:4 → New.Vojta.Inequality.LogJacobianBound
src/New/Extras/MumfordTate/IntegralCocharacter.lean:3 → New.Period.GaloisImage.ShortGrading.CartanCentralizer
src/New/Extras/MumfordTate.lean:3 → New.Period.Denominator.Envelope.DisjointSupports
src/New/Extras/MumfordTate.lean:4 → New.Period.GaloisImage.HodgeTate.Main
src/New/Extras/ArithmeticQuotients.lean:1 → New.Shimura.CanonicalTower.Existence
src/New/Extras/ArithmeticQuotients.lean:2 → New.Shimura.CanonicalTower.Szpiro
src/New/Faltings/Cosets/OffCosets.lean:3 → New.GeneralType.BigPairs.DimensionInduction
src/New/Faltings/Cosets/UenoForms.lean:2 → New.GeneralType.BigPairs.BoundaryPrimes
src/New/Faltings/Cosets/UenoForms.lean:3 → New.GeneralType.BigPairs.SmallTensors
src/New/Faltings/Shafarevich/GeneralType/SmallModel.lean:6 → New.GeneralType.UniformBounds.SpreadOutFamily
src/New/Faltings/Shafarevich/ModuliHeight.lean:3 → New.GeneralType.BigPairs.SmallTensors
src/New/GeneralType/BigPairs/DimensionInduction.lean:2 → New.Vojta.TangentVectors.OffHypersurfaces
src/New/GeneralType/BigPairs/LogTensorBound.lean:5 → New.Vojta.ShortBasis.Main
src/New/Lift/Adelic/FiltrationHeight.lean:2 → New.Foundations.Filtration.QuotientVolume
src/New/Lift/Pencil/JetCongruence.lean:1 → New.Foundations.Place.Pairing
src/New/Lift/Pencil/JetCongruence.lean:2 → New.Foundations.Sections.JetFiltration
src/New/Lift/Adelic/GoodReduction.lean:2 → New.ModP.ParabolicBundle.HNFiltration.Frobenius
src/New/Lift/DigitPoint/DigitFiltration.lean:1 → New.ModP.SpectralMeasure.Main
src/New/Lift/DigitPoint/DigitFiltration.lean:2 → New.ModP.SpectralMeasure.OsculatingCurve
src/New/Lift/DigitPoint/DigitFiltration.lean:3 → New.ModP.DigitProfile.DigitWeight
src/New/Lift/DigitPoint/DigitFiltration.lean:4 → New.ModP.NearlyUniform.Extension
src/New/Lift/DigitPoint/ParabolicDegree.lean:1 → New.ModP.SpectralMeasure.OsculatingCurve
src/New/Lift/DigitPoint/ParabolicDegree.lean:2 → New.ModP.Saturation.HNFamily
src/New/Lift/DigitPoint/SmallIntegers.lean:1 → New.ModP.NearlyUniform.Defs
src/New/Lift/FiltrationCone/CenteredPoints.lean:1 → New.ModP.CenteredPoint.Main
src/New/Lift/FiltrationCone/CenteredPoints.lean:2 → New.ModP.Family.Entropy
src/New/Lift/FiltrationCone/Defs.lean:2 → New.ModP.ParabolicBundle.HNFiltration.Basic
src/New/Lift/Height/Lipschitz.lean:3 → New.ModP.Family.Entropy
src/New/Lift/Pencil/DiscPairing.lean:2 → New.ModP.ParabolicBundle.Reduction
src/New/Lift/Pencil/Profiles.lean:2 → New.ModP.DigitProfile.Window
src/New/Lift/Adelic/FiltrationHeight.lean:1 → New.Model.Adelic.LocalPairing
src/New/Lift/Adelic/GoodReduction.lean:1 → New.Model.Adelic.Reduction
src/New/Lift/FibreHeight/Poles.lean:1 → New.Model.Adelic.Pencil.Capacity
src/New/Lift/FiltrationCone/Defs.lean:1 → New.Model.Adelic.Main
src/New/Lift/FiltrationCone/LocalPairing.lean:1 → New.Model.Adelic.LocalPairing
src/New/Lift/Height/Limit.lean:2 → New.Model.Adelic.LocalPairing
src/New/Lift/Height/Limit.lean:3 → New.Model.Gaussian.Model.ConditionalProjection
src/New/Lift/Pencil/DiscPairing.lean:3 → New.Model.Adelic.Reduction
src/New/Mixed/Heights/LogKodaira.lean:3 → New.GeneralType.BigPairs.SmallTensors
src/New/Mixed/Heights/Szpiro.lean:3 → New.GeneralType.BigPairs.BoundaryPrimes
src/New/Mixed/Heights/Szpiro.lean:4 → New.GeneralType.BigPairs.DimensionInduction
src/New/Mixed/Heights/PeriodBound.lean:5 → New.Period.Main
src/New/Mixed/ThetaModel/Torsion.lean:5 → New.Period.AlgebraicPoint.Height
src/New/Mixed/Counting/Points.lean:3 → New.Shimura.ZilberPink.Counting.Incidence
src/New/Mixed/Counting/Tameness.lean:4 → New.Shimura.ZilberPink.Counting.TameMap
src/New/Mixed/Counting/Tameness.lean:7 → New.Shimura.ZilberPink.Counting.TameOnSiegelSet
src/New/Mixed/Counting/Tameness.lean:8 → New.Shimura.CanonicalTower.Theta
src/New/Mixed/Dichotomy/DegenerationDescends.lean:4 → New.Shimura.GaloisOrbit.SmallSlice
src/New/Mixed/Dichotomy/Family.lean:3 → New.Shimura.GaloisOrbit.SmallSlice
src/New/Mixed/Dichotomy/LevelCovers.lean:1 → New.Shimura.GaloisOrbit.UniformizedModel.Division
src/New/Mixed/Dichotomy/LevelCovers.lean:2 → New.Shimura.GaloisOrbit.UniformizedModel.Covers
src/New/Mixed/Quotient/Heights.lean:3 → New.Shimura.ZilberPink.Quotient.Equations
src/New/Mixed/ThetaModel/Bounded.lean:6 → New.Shimura.CanonicalTower.EffectiveTower
src/New/Mixed/ThetaModel/Effective.lean:7 → New.Shimura.ZilberPink.Counting.TameOnSiegelSet
src/New/Mixed/ThetaModel/Effective.lean:8 → New.Shimura.CanonicalTower.Theta
src/New/Mixed/ThetaModel/Uniformized.lean:5 → New.Shimura.GaloisOrbit.UniformizedModel.Basic
src/New/ModP/ParabolicBundle/LimitBundleFiltration.lean:3 → New.Foundations.Sections.BundleFiltration
src/New/ModP/ParabolicBundle/LocalParabolicDegree.lean:2 → New.Foundations.Sections.LocalDegree
src/New/ModP/ParabolicBundle/ParabolicDegree.lean:4 → New.Foundations.Sections.HarderNarasimhan
src/New/ModP/ParabolicBundle/Reduction.lean:1 → New.Foundations.Sections.HarderNarasimhan
src/New/ModP/SpectralMeasure/Orbit/Characters.lean:1 → New.Foundations.RankModule.Dimension
src/New/ModP/SpectralMeasure/Orbit/LinearTorus.lean:1 → New.Foundations.RankModule.Levels
src/New/ModP/SpectralMeasure/Orbit/Splitting.lean:1 → New.Foundations.Filtration.Split
src/New/ModP/CenteredPoint/SelfSimilar.lean:1 → New.Model.Gaussian.Model.Rotation
src/New/ModP/Family/EntropyCone.lean:1 → New.Model.Gaussian.Model.ConditionalProjection
src/New/Model/Adelic/Lattices/Defs.lean:2 → New.Foundations.Place.Pairing
src/New/Model/Adelic/Pencil/Capacity.lean:4 → New.Foundations.Sections.HarderNarasimhan
src/New/Model/Adelic/Pencil/FarPoint.lean:3 → New.Foundations.Sections.Parabolic
src/New/Model/Gaussian/LogVolume/Basic.lean:3 → New.Foundations.RankModule.LogVolume
src/New/Model/Gaussian/LogVolume/Realization.lean:3 → New.Foundations.Place.Basic
src/New/Model/Gaussian/Model/Basic.lean:2 → New.Foundations.RankModule.GeneratedHom
src/New/Model/Gaussian/Model/Laws.lean:5 → New.Foundations.Filtration.Split
src/New/Model/Gaussian/Model/OfLogVolume.lean:1 → New.Foundations.RankModule.Subquotient
src/New/Model/Gaussian/Model/Steps.lean:1 → New.Foundations.Place.GenericFibre
src/New/Model/Geodesic/Compactness.lean:1 → New.Seed.Tensor.Duality
src/New/Model/Geodesic/Main.lean:3 → New.Seed.Main
src/New/Model/Geodesic/RandomPoint.lean:1 → New.Seed.Tensor.Duality
src/New/Period/AlgebraicPoint/Coordinates.lean:1 → New.Shimura.CanonicalTower.Graph
src/New/Period/AlgebraicPoint/Coordinates.lean:2 → New.Shimura.CanonicalTower.Small
src/New/Period/AlgebraicPoint/Coordinates.lean:3 → New.Shimura.GaloisOrbit.Descent
src/New/Period/AlgebraicPoint/SplittingExtension.lean:1 → New.Shimura.CanonicalTower.QuasiSplit
src/New/Period/Defs.lean:8 → New.Shimura.CanonicalTower.SpecialEquations
src/New/Period/Defs.lean:9 → New.Shimura.CanonicalTower.EffectiveTower
src/New/Period/Denominator/Main.lean:3 → New.Shimura.GaloisOrbit.Descent
src/New/Period/Display/DeRhamPrime/Basis.lean:3 → New.Shimura.SmallForms.JetProductPolynomials
src/New/Period/GaloisImage/Functoriality.lean:2 → New.Shimura.GaloisOrbit.Descent
src/New/Period/IntegralModel/Component.lean:1 → New.Shimura.CanonicalTower.LevelDetection
src/New/Period/IntegralModel/Component.lean:8 → New.Shimura.GaloisOrbit.SmallSlice
src/New/Period/IntegralModel/GoodPrimes/AwayFromBoundary.lean:5 → New.Shimura.CanonicalTower.LevelCover
src/New/Period/IntegralModel/GoodPrimes/Main.lean:12 → New.Shimura.CanonicalTower.Existence
src/New/Period/IntegralModel/GoodPrimes/Smooth.lean:4 → New.Shimura.CanonicalTower.EffectiveProperness
src/New/Period/Main.lean:6 → New.Shimura.CanonicalTower.Graph
src/New/Period/Main.lean:7 → New.Shimura.CanonicalTower.Small
src/New/Period/Translates/AuxiliaryForms/ExponentialHeight.lean:1 → New.Shimura.SmallForms.SmallWronskians
src/New/Period/Translates/AuxiliaryForms/HeckeCore.lean:4 → New.Shimura.CanonicalTower.LevelDetection
src/New/Period/Translates/AuxiliaryForms/Main.lean:7 → New.Shimura.SmallForms.SmallBase
src/New/Period/Translates/AuxiliaryForms/Main.lean:9 → New.Shimura.CanonicalTower.LevelDetection
src/New/Period/Translates/AuxiliaryForms/Translate.lean:5 → New.Shimura.SmallForms.Model.Existence
src/New/Period/Translates/Determinant/Liouville.lean:9 → New.Shimura.CanonicalTower.Existence
src/New/Period/Translates/SliceIsogeny/SliceCount.lean:4 → New.Shimura.ZilberPink.Counting.SemiRational
src/New/Period/Translates/SliceIsogeny/SliceCount.lean:5 → New.Shimura.ZilberPink.Counting.TameOnSiegelSet
src/New/Period/SplitPrimes/FrobeniusDensity.lean:10 → New.Zeta.RiemannHypothesis.Main
src/New/Shimura/SiegelVariety/Bounds.lean:4 → New.Abelian.ThetaBound.Szpiro
src/New/Shimura/CanonicalTower/Szpiro.lean:3 → New.GeneralType.BigPairs.Main
src/New/Shimura/ZilberPink/Main.lean:3 → New.Period.Main
src/New/Shimura/GaloisOrbit/Families/Main.lean:2 → New.WittVanishing.Range
src/Theorems/FaltingsHeight.lean:2 → New.Abelian.FaltingsHeight.SemistableModel
src/Theorems/FaltingsHeight.lean:3 → New.Abelian.FaltingsHeight.SlopeSharp
src/Theorems/LangSilverman.lean:1 → New.Abelian.LangSilverman.SmallPoints
src/Theorems/AbcManyTerms.lean:2 → New.Corollaries.ManyTermAbc.Main
src/Theorems/Bridge/Curves.lean:5 → New.Corollaries.Mordell.PlaneCurve
src/Theorems/Bridge/Subspace.lean:2 → New.Corollaries.Subspace.LinearForms
src/Theorems/FourTerm.lean:4 → New.Corollaries.FourTerm.Main
src/Theorems/Mordell.lean:3 → New.Corollaries.Mordell.SpecialCurves
src/Theorems/NumberFields.lean:1 → New.Corollaries.FieldCount.UnramifiedOutside
src/Theorems/PolynomialMaps.lean:1 → New.Corollaries.IntegerValues.FueterPolya
src/Theorems/PolynomialMaps.lean:2 → New.Corollaries.PowerSum.InjectivePolynomial
src/Theorems/PolynomialMaps.lean:3 → New.Corollaries.RationalValues.NoBijection
src/Theorems/Positivity.lean:1 → New.Corollaries.PowerSum.Recurrence.Dichotomy
src/Theorems/Roth.lean:2 → New.Corollaries.Subspace.RothRidout
src/Theorems/SerreUniformity.lean:2 → New.Corollaries.Serre.Explicit
src/Theorems/Skolem.lean:1 → New.Corollaries.PowerSum.Recurrence.Zeros
src/Theorems/SumProduct.lean:2 → New.Corollaries.SumProduct.Explicit
src/Theorems/Szpiro.lean:4 → New.Corollaries.Szpiro
src/Theorems/BogomolovMiyaokaYau.lean:3 → New.Curves.CanonicalClass.Bounds
src/Theorems/Sanity.lean:18 → New.Curves.CanonicalClass.Bounds
src/Theorems/Shafarevich.lean:3 → New.Curves.Shafarevich.Main
src/Theorems/SharpMordell.lean:1 → New.Curves.SharpMordell.Main
src/Theorems/Faltings.lean:4 → New.Faltings.Cosets.Abelian
src/Theorems/GroupsWithLogForms.lean:2 → New.Faltings.Cosets.Finite
src/Theorems/ShafarevichVarieties.lean:1 → New.Faltings.Shafarevich.GeneralType.Main
src/Theorems/ShafarevichVarieties.lean:2 → New.Faltings.Shafarevich.Hypersurfaces.Main
src/Theorems/BombieriLang.lean:1 → New.GeneralType.Heights.Projective
src/Theorems/Bridge/Curves.lean:6 → New.GeneralType.UniformBounds.Curve
src/Theorems/Bridge/VarietySize.lean:3 → New.GeneralType.Heights.General
src/Theorems/LangVojta.lean:2 → New.GeneralType.Heights.Algorithm
src/Theorems/UniformBombieriLang.lean:1 → New.GeneralType.UniformBounds.Points
src/Theorems/ZilberPink.lean:2 → New.Mixed.Quotient.Main
src/Theorems/Torsion.lean:3 → New.Shimura.CMTorsion.Main
src/Theorems/ZilberPink.lean:3 → New.Shimura.ZilberPink.Quotient.Heights
src/Theorems/Abc.lean:1 → New.Vojta.Abc.Rational
src/Theorems/AbcNumberField.lean:3 → New.Vojta.Abc.SlopeOne
src/Theorems/AbcNumberField.lean:4 → New.Vojta.Abc.SlopeTwo
src/Theorems/Bridge/AbcNumberField.lean:1 → New.Vojta.RelativeAbc
src/Theorems/Sanity.lean:19 → New.Vojta.Inequality.Scheme.Constants
src/Theorems/Vojta.lean:4 → New.Vojta.Inequality.Scheme.Constants
src/Theorems/Artin.lean:2 → New.Zeta.Artin.Dedekind
src/Theorems/Artin.lean:3 → New.Zeta.Artin.Holomorphy
src/Theorems/Bridge/CyclotomicZeta.lean:1 → New.Zeta.RiemannHypothesis.Main
src/New/Vojta/Abc/OrderApproximation.lean:2 → New.WittVanishing.Atlas.OrderWithModulus
src/New/Vojta/Abc/WittVanishingOnLine.lean:1 → New.WittVanishing.Main
src/New/Vojta/Abc/WittVanishingOnLine.lean:2 → New.WittVanishing.JetElimination.Main
src/New/Vojta/TangentVectors/Atlas.lean:2 → New.WittVanishing.Main
src/New/Vojta/TangentVectors/Hypersurface.lean:5 → New.WittVanishing.Main
src/New/Vojta/TangentVectors/Jet/Elimination.lean:2 → New.WittVanishing.JetElimination.Main
src/New/Vojta/TangentVectors/Minima.lean:1 → New.WittVanishing.Main
src/New/WittVanishing/JetDuality/Defs.lean:3 → New.Foundations.Filtration.Events
src/New/WittVanishing/JetDuality/DistributionModel.lean:3 → New.Foundations.RankModule.Levels
src/New/WittVanishing/JetDuality/Margins.lean:1 → New.Foundations.Filtration.Events
src/New/WittVanishing/DigitHeight/DivisorPairing.lean:1 → New.Lift.Height.DigitPoints
src/New/WittVanishing/DigitHeight/ProjectionsAndTails.lean:1 → New.Lift.Height.DigitPoints
src/New/WittVanishing/FractionHeight/Basic.lean:2 → New.Lift.FullNorm.Interpolation
src/New/WittVanishing/FractionHeight/OneStep.lean:3 → New.Lift.FullNorm.Interpolation
src/New/WittVanishing/JetDuality/DistributionModel.lean:4 → New.ModP.SpectralMeasure.Orbit.Splitting
src/New/WittVanishing/JetDuality/Distributive.lean:2 → New.ModP.SpectralMeasure.Vector
src/New/WittVanishing/JetDuality/Main.lean:3 → New.ModP.DigitProfile.DigitWeight
src/New/WittVanishing/JetDuality/WittAction/DigitExtension.lean:3 → New.ModP.SpectralMeasure.Orbit.Scalars
src/New/WittVanishing/JetDuality/WittAction/Translation.lean:3 → New.ModP.SpectralMeasure.Orbit.LinearTorus
src/New/WittVanishing/DigitHeight/FarPencilLaw.lean:2 → New.Model.Adelic.Pencil.Law
src/New/WittVanishing/DigitHeight/Scales.lean:5 → New.Model.Adelic.Main
src/New/WittVanishing/Interpolant/Defs.lean:3 → New.Model.Adelic.Pencil.FarPoint
src/New/WittVanishing/OneDenominator/SolutionAtPrime.lean:1 → New.Model.Adelic.Pencil.FarPoint
src/New/Zeta/FixedPrime/Central.lean:1 → New.Lift.FullNorm.Shear
src/New/Zeta/FixedPrime/Polygon.lean:2 → New.Lift.FullNorm.Rules
src/New/Zeta/HeightUpperBound/Charts.lean:1 → New.Lift.FullNorm.Rules
src/New/Zeta/HeightUpperBound/Jets.lean:1 → New.Lift.FibreHeight.Main
src/New/Zeta/HeightUpperBound/Jets.lean:3 → New.Lift.FullNorm.Interpolation
src/New/Zeta/HeightUpperBound/Tree/OddPullback.lean:1 → New.Lift.FullNorm.Shear
src/New/Zeta/HeightUpperBound/Tree/OddPullback.lean:2 → New.Lift.FullNorm.Rules
src/New/Zeta/LocalGain.lean:1 → New.Lift.Height.DigitPoints
src/New/Zeta/FixedPrime/Swap.lean:1 → New.ModP.ParabolicBundle.HNFiltration.Perturbation
src/New/Zeta/HeightUpperBound/Tree/FamilyFibre.lean:1 → New.ModP.Saturation.HNFamily
src/New/Zeta/PrimeSide/WindowStack.lean:2 → New.ModP.DigitProfile.Integral
```
</details>

<details><summary>Full 905-file adjacency list in dependency order, including the 27 Theorems/Bridge files</summary>

Each row gives a topological ID and the Lean module name. Replace dots by slashes and append .lean under src/. Each line→ID pair locates the import in that row. Base library imports are suppressed in this view. Their cross-group totals are above.

```text
1 New.Model.Geodesic.ValuedPoints.Weave 
2 New.Seed.VertexReduction.Weight 
3 New.Shimura.ZilberPink.Counting.FirstCrossing 
4 New.WittVanishing.JetDuality.Moments 
5 Theorems.Bridge.Radical 
6 Theorems.Bridge.GeneralizedFermat 
7 Theorems.Bridge.Northcott 
8 Theorems.Bridge.RationalApproximation 
9 Theorems.Bridge.SiegelDescent 
10 Theorems.Bridge.FermatCurve 
11 New.ModP.DigitProfile.Basic 
12 New.Vojta.AuxiliaryPolynomial.Gibbs 
13 New.Foundations.RankModule.Premodule 
14 New.Model.Gaussian.LogVolume.Convexity 
15 Theorems.Bridge.MixedShimura 
16 New.Zeta.PrimeSide.Defs 
17 New.ModP.DigitProfile.Window 1→11
18 New.Curves.SharpMordell.MilnorWood.CumulativeMass 
19 New.Seed.PlaneGraphs.Discs 
20 New.ModP.SpectralMeasure.ResidueReduction 
21 New.Model.Gaussian.Profile.Basic 
22 New.Foundations.RankModule.Points 1→13
23 New.ModP.DigitProfile.Integral 1→17
24 New.Seed.PlaneGraphs.Substitution 1→19
25 New.Seed.VertexModels.Defs 1→19
26 New.Curves.SharpMordell.MilnorWood.PoleOrder 
27 New.Curves.SharpMordell.PointedCurve.Monodromy.TranslationNumber 
28 New.Model.Gaussian.Profile.Copies 1→21
29 New.Foundations.RankModule.Defs 1→22
30 New.ModP.DigitProfile.DigitWeight 1→23
31 New.Zeta.PrimeSide.WindowStack 2→23
32 New.Seed.PlaneGraphs.PlanarityCertificate 1→19
33 New.Seed.Uncrossing.PlanarContraction 1→24
34 New.Seed.VertexModels.Gluing 1→25 2→24
35 New.Seed.VertexModels.Grouping 1→25
36 New.Seed.VertexModels.Labels 1→25
37 New.Seed.VertexReduction.Defs 1→25 2→2
38 New.Model.Gaussian.Profile.Frame 1→28
39 New.Foundations.RankModule.Operations 1→29
40 New.Zeta.PrimeSide.StepFunctions 1→16 2→31
41 New.Foundations.Filtration.BusemannPairing 
42 New.Model.Gaussian.Model.ConditionalProjection 1→28
43 New.Seed.Uncrossing.Grid 1→33
44 New.Seed.VertexReduction.DegreeReduction 1→35 2→33
45 New.Seed.Diagonalization.Defs 1→37
46 New.Seed.VertexReduction.Patches 1→35 2→36 3→37
47 New.Seed.VertexReduction.Truncation 1→37
48 New.Curves.SharpMordell.MilnorWood.Connection 2→18
49 New.Foundations.RankModule.Products 1→39
50 New.ModP.Family.EntropyCone 1→42
51 New.Seed.Uncrossing.Network 2→43
52 New.Foundations.RankModule.Hom 1→49
53 New.ModP.Family.Info 1→50
54 New.Seed.Diagonalization.Listing 1→45
55 New.Seed.Uncrossing.NonCrossing 1→51
56 New.Seed.VertexReduction.PatchNetwork 1→46 2→51
57 New.Corollaries.SumProduct.SlopeClustering 
58 New.Vojta.AuxiliaryPolynomial.Level 
59 New.Foundations.RankModule.Definable 1→52
60 New.ModP.Family.OppositeInfo 1→53
61 New.Seed.Diagonalization.Evaluator 1→54
62 New.Seed.Diagonalization.PatchEvaluation 1→46 2→54
63 New.Seed.Tensor.Hull 
64 New.Corollaries.SumProduct.Refinement 2→57
65 New.Vojta.AuxiliaryPolynomial.SiegelLemma 1→58 2→12
66 New.Foundations.Filtration.Split 
67 New.Foundations.RankModule.Continuity 1→59
68 New.ModP.Family.Basic 2→60
69 New.Seed.Tensor.AsymptoticRestriction 3→63
70 New.Corollaries.SumProduct.EntropyBounds 1→64
71 New.WittVanishing.Atlas.BoundedValuation 
72 New.Corollaries.FourTerm.FermatSeptic.Tangent 
73 New.Foundations.Filtration.FiltrationPairing 1→41
74 New.Foundations.Filtration.Events 1→66
75 New.Foundations.Place.Basic 1→67
76 New.Foundations.RankModule.Completion 1→67
77 New.Foundations.RankModule.Dimension 1→67
78 New.ModP.Family.Order 1→68
79 New.Seed.Tensor.Sums 2→69
80 New.WittVanishing.JetDuality.Block 
81 New.WittVanishing.JetElimination.Defs 
82 New.Corollaries.FourTerm.FermatSeptic.PlaneCoeff 1→72
83 New.Corollaries.FourTerm.FermatSeptic.RatioLogDeriv 1→72
84 New.Foundations.Filtration.QuotientVolume 4→67 6→73
85 New.Foundations.Place.Ray 1→75
86 New.Foundations.RankModule.LogVolume 2→76
87 New.Foundations.RankModule.Filtration 1→77
88 New.ModP.Family.SubtractInfo 1→78
89 New.Seed.Tensor.Functional 1→79
90 New.Vojta.AuxiliaryPolynomial.Poles 4→65
91 New.Vojta.TangentVectors.Jet.Taylor 
92 New.WittVanishing.JetDuality.Defs 2→80 3→74
93 New.WittVanishing.JetDuality.Pairing 2→80 3→4
94 New.WittVanishing.JetElimination.Eliminant 5→81
95 New.Corollaries.FourTerm.FermatSeptic.SepticForms 1→82 2→83
96 New.Model.Gaussian.LogVolume.Basic 3→86 4→38
97 New.Foundations.Place.GenericFibre 1→85 2→87
98 New.Foundations.RankModule.GeneratedHom 1→76 2→87
99 New.Foundations.RankModule.Levels 1→87 2→66
100 New.Foundations.RankModule.Subquotient 1→87
101 New.ModP.Family.Lattice 1→88
102 New.Seed.Tensor.Duality 2→89
103 New.Vojta.AuxiliaryPolynomial.Main 1→90
104 New.Vojta.TangentVectors.Jet.Schwarz 1→90 2→91
105 New.WittVanishing.JetDuality.Margins 1→74 2→92
106 New.WittVanishing.JetElimination.Main 3→94
107 New.Model.Gaussian.LogVolume.Realization 1→14 2→96 3→75
108 New.Model.Gaussian.Rank.Defs 1→38 2→96
109 New.Foundations.Place.IntegralStructure 1→87 2→97
110 New.Model.Gaussian.Model.Basic 1→28 2→98
111 New.ModP.Family.Entropy 1→101
112 New.ModP.Family.Indicator 1→101
113 New.ModP.NearlyUniform.Extension 2→88 3→101
114 New.Model.Geodesic.Compactness 1→102
115 New.Model.Geodesic.RandomPoint 1→102
116 New.Seed.Uncrossing.ThinCycles 2→102 3→51
117 New.Vojta.Abc.AuxiliaryPolynomial 1→103
118 New.Vojta.TangentVectors.Jet.Elimination 1→91 2→106
119 New.WittVanishing.JetElimination.Line 3→106
120 New.Model.Gaussian.Model.Steps 1→97 2→107
121 New.Model.Gaussian.Rank.DilationSlope 1→108
122 New.Foundations.Place.Reduction 2→109 3→100
123 New.Model.Gaussian.Model.Laws 1→110 2→42 5→66
124 New.ModP.Family.Steps 1→112
125 New.ModP.NearlyUniform.Defs 1→113
126 New.ModP.Plane.Polynomials 
127 New.Model.Geodesic.ValuedPoints.BaseChange 1→114
128 New.Model.Geodesic.Convexity 3→115
129 New.Seed.Uncrossing.PatchLemma 2→116 3→55
130 New.Corollaries.Subspace.AuxiliaryParameters 1→118
131 New.Model.Gaussian.ProductFormula.Defs 3→121
132 New.Model.Gaussian.Rank.Tails 1→121
133 New.Foundations.Place.Pairing 1→73 2→122
134 New.Model.Gaussian.Model.OfLogVolume 1→100 2→123 3→120
135 New.Model.Gaussian.Model.Rotation 1→123
136 New.Foundations.Sections.Saturated 2→87
137 New.Model.Geodesic.ValuedPoints.AdelicLogBounds 1→127
138 New.Model.Geodesic.Basic 1→128 2→114
139 New.Seed.VertexReduction.PatchReplacement 1→32 2→44 3→56 4→129
140 New.Corollaries.Subspace.AuxiliaryPolynomial 2→130 3→65
141 New.Model.Gaussian.ProductFormula.MeanSlope 1→131 2→132
142 New.Model.Adelic.Lattices.Defs 2→133 3→123
143 Theorems.Bridge.MultiplicativeGroup 
144 New.Corollaries.IntegerValues.TermCancellation 
145 New.Curves.SharpMordell.MilnorWood.Curve 3→26 4→48
146 New.Foundations.Sections.Parabolic 1→136
147 New.Foundations.Sections.Subbundle 4→76 5→136
148 New.Model.Gaussian.Layout.GHZRate 2→138
149 New.Model.Geodesic.NormedPlane.Existence 1→138 2→115
150 New.Model.Geodesic.ValuedPoints.ExactMetric 1→138
151 New.Seed.Diagonalization.NodeSurface 1→45 2→34 3→139 4→43
152 New.Seed.VertexReduction.Main 1→139 2→47
153 New.Model.Adelic.Lattices.BuiltFrom 2→142
154 New.Foundations.Sections.JetFiltration 1→146
155 New.Model.Adelic.Pencil.FarPoint 3→146
156 New.Foundations.Sections.BundleFiltration 2→146 3→147 4→66
157 New.Model.Gaussian.Layout.Basic 1→148
158 New.Model.Geodesic.NormedPlane.Minimal 2→149
159 New.Model.Geodesic.ValuedPoints.Segments 2→137 3→150 4→1
160 New.Seed.Diagonalization.NoVertexReduction 2→151 3→61 4→62
161 New.Model.Adelic.Defs 1→153 2→135
162 New.Lift.Pencil.JetCongruence 1→133 2→154
163 New.Foundations.Sections.LocalDegree 1→73 2→154 3→156
164 New.ModP.ParabolicBundle.LimitBundleFiltration 3→156
165 New.Model.Gaussian.Layout.Comparison 4→157
166 New.Seed.Main 1→152 2→160
167 New.Model.Adelic.Degree.Existence 2→161
168 New.Model.Adelic.Degree.SlopeInequality 1→161
169 New.Model.Adelic.Reduction 3→161
170 New.Foundations.Sections.HarderNarasimhan 2→163
171 New.ModP.ParabolicBundle.Degree 1→164
172 New.ModP.ParabolicBundle.LocalParabolicDegree 1→164 2→163
173 New.Model.Gaussian.Layout.TwistedProduct 1→165
174 New.Model.Geodesic.Main 1→159 2→158 3→166
175 New.Model.Adelic.LocalPairing 1→168
176 New.Vojta.Inequality.Scheme.FrameLemma 
177 New.ModP.ParabolicBundle.Reduction 1→170
178 New.ModP.ParabolicBundle.ParabolicDegree 2→172 3→171 4→170
179 New.Model.Gaussian.Layout.RateAdditivity 1→173
180 New.Lift.Adelic.FiltrationHeight 1→175 2→84
181 New.Model.Adelic.Pencil.Capacity 3→175 4→170
182 Theorems.Bridge.ProjectiveLine 
183 New.Lift.Pencil.DiscPairing 1→162 2→177 3→169
184 New.ModP.ParabolicBundle.HNFiltration.Basic 2→178
185 New.Model.Gaussian.Layout.Sums 1→179
186 New.Lift.FibreHeight.Poles 1→181
187 New.Model.Adelic.Pencil.Law 1→181 2→155
188 New.Corollaries.Serre.SupMean 
189 New.Corollaries.Serre.Abel.Weight 
190 New.Period.IntegralModel.Frobenius.MaximalDifferent 
191 New.ModP.ParabolicBundle.HNFiltration.Frobenius 2→184
192 New.ModP.ParabolicBundle.HNFiltration.Perturbation 1→184
193 New.Model.Gaussian.Rank.Edge 1→185
194 New.Model.Gaussian.Spreading.Basic 1→174 2→185
195 New.Lift.FibreHeight.Main 1→180 2→186
196 New.Corollaries.Serre.Hyperplanes 2→189
197 New.Lift.Adelic.GoodReduction 1→169 2→191 3→180
198 New.ModP.ParabolicBundle.HNFiltration.FullContact 1→191
199 New.ModP.Plane.Inequality 1→191 2→126
200 New.Model.Gaussian.Rank.MatrixLayout 1→193 2→38 3→127
201 New.Model.Gaussian.Spreading.TightSets 1→194
202 New.Shimura.GaloisOrbit.Families.SparseTranslates 
203 New.Vojta.Derivations.Constant 
204 New.Vojta.TangentVectors.Parameters 2→103 3→118
205 New.Vojta.Abc.Centre 
206 New.ModP.Plane.Superadditivity 1→199
207 New.Model.Gaussian.Rank.Existence 2→108 3→200
208 New.Model.Gaussian.Spreading.Triangle 1→200 2→194
209 New.Model.Gaussian.Spreading.CutTightSet 1→201
210 New.Vojta.TangentVectors.AuxiliaryPolynomial 1→204 2→104
211 New.Corollaries.Serre.Abel.HeckeRelation 3→189
212 New.Corollaries.ManyTermAbc.Flag 
213 New.ModP.CenteredPoint.SelfSimilar 1→135 2→198 3→50 4→206
214 New.ModP.SpectralMeasure.Orbit.Splitting 1→66 2→198 4→206
215 New.Model.Gaussian.Spreading.Contraction 1→209
216 New.Corollaries.Serre.Abel.Series 1→211
217 New.Corollaries.FourTerm.FermatSeptic.Fontaine 
218 Theorems.Bridge.FermatForms 
219 Theorems.Bridge.ThreePoints 
220 New.WittVanishing.CriticalValue.Defs 
221 New.ModP.CenteredPoint.Main 1→78 2→213
222 New.ModP.SpectralMeasure.Orbit.LinearTorus 1→99 2→214
223 New.WittVanishing.JetDuality.DistributionModel 2→105 3→99 4→214
224 New.Model.Gaussian.Spreading.Main 2→215
225 New.Corollaries.Serre.Abel.Pole 1→216
226 New.Corollaries.FourTerm.FermatSeptic.Reordering 1→82 2→217
227 New.WittVanishing.Atlas.OrderWithModulus 3→220
228 New.WittVanishing.CriticalValue.SeparatingPolynomial 1→220
229 New.WittVanishing.CriticalValue.SmallMultiples 4→220
230 New.ModP.Saturation.HNFamily 1→101 2→221
231 New.WittVanishing.JetDuality.WittAction.Translation 2→223 3→222
232 New.Model.Gaussian.ProductFormula.LocalFunctional 2→224 3→208
233 New.Corollaries.Serre.Abel.Zeros 1→225
234 New.Corollaries.Serre.Conjugates 
235 New.Period.Crystalline.MaximumPrinciple 
236 New.Vojta.Abc.OrderApproximation 1→205 2→227
237 New.WittVanishing.Atlas.Basic 1→71 2→227
238 New.WittVanishing.Gluing.PartitionOfUnity 1→227
239 New.WittVanishing.CriticalValue.ShortRelations 1→229
240 New.ModP.Saturation.Basic 1→230 2→101 3→184 4→206
241 New.WittVanishing.JetDuality.Interpolation 1→231
242 New.Model.Gaussian.ProductFormula.Rank 1→207 2→131 3→232
243 New.Corollaries.Serre.HeckeDivisorBounds 1→233 3→188
244 New.Corollaries.Serre.Reduction 2→234
245 New.Corollaries.Serre.SmallIsogenyReflection 1→196 2→234
246 New.Period.Crystalline.MaximumPrincipleBdR 2→235
247 New.Corollaries.IntegerValues.JacobianBound 3→144
248 New.Corollaries.IntegerValues.Section 
249 New.Vojta.Abc.Chart 2→205 3→236 4→90
250 New.WittVanishing.OneDenominator.Defs 1→237
251 New.WittVanishing.CriticalValue.Main 3→228 4→239
252 New.ModP.Saturation.Least 1→240
253 New.WittVanishing.JetDuality.Annihilator 1→241 2→93
254 New.Model.Gaussian.ProductFormula.InvariantMean 1→242 2→141
255 New.Corollaries.Serre.LeadingValue 2→234 3→243
256 New.Curves.SharpMordell.MilnorWood.OrderedMonodromy 
257 New.ModP.Saturation.PencilFibre 1→252
258 New.ModP.SpectralMeasure.Defs 1→11 2→124 3→252 4→20
259 New.Model.Gaussian.Main 1→134 2→254
260 New.Corollaries.Serre.Intersection 2→196 3→255
261 New.ModP.Arc.KeepArc 1→124 2→257
262 New.ModP.SpectralMeasure.Laws 1→258 2→257
263 New.Model.Adelic.Lattices.StepLattice 1→259 2→153
264 New.Corollaries.Serre.Frobenius 3→260
265 New.Corollaries.Serre.RootDiscriminant 2→260 3→245
266 New.ModP.Arc.ArcPart 1→261
267 New.ModP.SpectralMeasure.Vector 1→262
268 New.Model.Adelic.Lattices.Hadamard 1→263
269 New.Corollaries.Serre.Main 3→264 4→244 5→265
270 New.ModP.SpectralMeasure.Main 1→111 2→258 3→266
271 New.ModP.SpectralMeasure.Orbit.Characters 1→77 2→101 3→267
272 New.WittVanishing.JetDuality.Distributive 2→267
273 New.Model.Adelic.Main 1→268 2→167
274 New.Abelian.FaltingsHeight.IsogenyDegrees 
275 New.Vojta.Foliation.GenericPoint 
276 New.Vojta.TangentVectors.Defs 
277 New.ModP.SpectralMeasure.Orbit.Subspaces 1→271 2→214
278 New.WittVanishing.JetDuality.Cell 1→272 2→223
279 New.Lift.FiltrationCone.Defs 1→273 2→184
280 New.Vojta.Foliation.Calculus 3→275 4→276
281 New.Vojta.RootVelocity.ShortOverSubfield 1→276
282 New.Vojta.TangentLifting.Defs 2→276
283 New.Vojta.TangentVectors.Congruence 4→204 5→276
284 New.ModP.SpectralMeasure.Orbit.Lines 1→277
285 New.Lift.FiltrationCone.GenericReduction 1→197 2→279
286 New.Corollaries.PowerSum.Recurrence.Tame 
287 New.Vojta.TangentLifting.MovingSpaces 2→282
288 New.ModP.SpectralMeasure.Orbit.Diagonal 1→284
289 New.Lift.FiltrationCone.CenteredPoints 1→221 2→111 3→285
290 New.Vojta.TangentLifting.OneVariable 3→287
291 New.Vojta.TangentLifting.SlowFamilies 2→287
292 New.ModP.SpectralMeasure.Orbit.Scalars 2→288
293 New.Lift.FiltrationCone.LocalPairing 1→175 3→289
294 New.Vojta.Foliation.SecondFundamentalForm 1→291 2→287 5→280
295 New.Vojta.TangentLifting.ScalingFactors 5→291
296 New.ModP.SpectralMeasure.OsculatingCurve 3→292 4→23
297 New.WittVanishing.JetDuality.WittAction.DigitExtension 2→223 3→292
298 New.Lift.Height.Limit 2→175 3→42 4→293
299 New.Lift.Pencil.Reduction 1→183 2→293 3→279
300 New.Vojta.Foliation.ExteriorDerivative 1→294
301 New.Vojta.RootVelocity.Main 5→290 6→295 7→281
302 New.Vojta.TangentLifting.Main 3→290 4→295
303 New.Period.Translates.FarFromCommuting.GraphPlucker 
304 New.Lift.DigitPoint.DigitFiltration 1→270 2→296 3→30 4→113 5→289
305 New.WittVanishing.JetDuality.Main 1→253 2→297 3→30 4→278
306 New.Lift.Height.Lipschitz 2→289 3→111 4→298 5→195
307 New.Lift.Pencil.Conditions 1→299
308 New.Vojta.ShortBasis.MovingCoefficients 4→275 5→302
309 New.Corollaries.Mordell.Model 
310 New.Shimura.GaloisOrbit.Families.NearlySuperharmonic 
311 New.GeneralType.Hyperbolic.LogVectorField.Basic 
312 New.Shimura.ZilberPink.Counting.ControlledArea 
313 New.Lift.DigitPoint.Basic 1→304
314 New.Corollaries.Mordell.AuxiliaryFunction 4→309
315 New.Corollaries.Mordell.Reduction 4→309
316 New.Shimura.GaloisOrbit.Families.ShortSpan 1→310
317 New.GeneralType.Hyperbolic.LogVectorField.Discs 3→311
318 New.GeneralType.Hyperbolic.LogVectorField.Existence 1→311
319 New.GeneralType.Hyperbolic.LogVectorField.Flow 1→311
320 New.Curves.SharpMordell.MilnorWood.Limit 8→145
321 New.Curves.SharpMordell.MilnorWood.AlgebraicTower 8→256
322 New.Shimura.GaloisOrbit.Families.SmallVarietyThrough 
323 New.Shimura.ZilberPink.Counting.LinearSystem 1→312
324 New.Lift.DigitPoint.ParabolicDegree 1→296 2→230 3→313
325 New.Lift.DigitPoint.Sheets 1→313
326 New.Curves.SharpMordell.MilnorWood.Halving 
327 New.Curves.CanonicalClass.Cover.Defs 
328 New.Corollaries.Mordell.SmallModel 2→309
329 New.GeneralType.Hyperbolic.LogVectorField.Curvature 1→317
330 New.GeneralType.Hyperbolic.LogVectorField.Equicontinuity 1→317
331 New.Curves.SharpMordell.MilnorWood.Variety 4→256 5→320
332 New.Period.Translates.AuxiliaryForms.BorderedInterpolation 
333 New.Period.Translates.AuxiliaryForms.SchwarzAllPlaces 
334 New.Vojta.Inequality.Determinant 4→281
335 New.Shimura.ZilberPink.Counting.ControlledSolution 2→323
336 New.Shimura.ZilberPink.Counting.SubspaceApproximation 1→323 2→3
337 New.Lift.Pencil.CheapestLifts 1→307 2→324 3→306
338 New.Lift.Pencil.Profiles 1→324 2→17
339 New.Lift.DigitPoint.Periods 1→325
340 Theorems.Bridge.WeilFunction 
341 New.GeneralType.Hyperbolic.Supersolution 2→329
342 New.Curves.SharpMordell.MilnorWood.MeromorphicLevels 1→321 3→331
343 New.Period.Translates.AuxiliaryForms.Torus 1→332
344 New.Shimura.ZilberPink.Counting.Hypersurface 3→336
345 New.Lift.DigitPoint.SmallIntegers 1→125 2→338 3→313
346 New.Lift.Pencil.Pairs 1→338
347 New.Lift.DigitPoint.Frobenius 2→293 3→339 4→313
348 Theorems.Bridge.ProjectiveLineHeights 1→182 2→340
349 New.GeneralType.Hyperbolic.Disc.Functional 2→341
350 New.GeneralType.Hyperbolic.Envelope 1→341
351 New.Curves.SharpMordell.MilnorWood.CliffordSeveri 1→342
352 New.Shimura.ZilberPink.Counting.SemiRational 2→344
353 New.Lift.Residue.BoxPair 1→347 2→345
354 New.Shimura.CMTorsion.AntilinearSubtorus 
355 New.GeneralType.Hyperbolic.Disc.Division 2→349
356 New.GeneralType.Hyperbolic.Bigness 2→350
357 New.Curves.SharpMordell.MilnorWood.Pseudoeffective 1→326 2→351
358 New.Shimura.ZilberPink.Counting.TameMap 3→352
359 New.Lift.Residue.Supermodular 1→293 2→353
360 New.GeneralType.Hyperbolic.Disc.FrameChange 2→355
361 New.GeneralType.Hyperbolic.Disc.Variation 1→319 2→355
362 New.Shimura.GaloisOrbit.Families.MonomialCurves 5→322
363 New.Lift.Residue.OneDigit 2→337 3→346 4→359
364 New.GeneralType.Hyperbolic.LowerBound 1→360 2→361
365 New.Lift.Residue.Main 1→363
366 New.Curves.SharpMordell.Family.Fibre 
367 New.GeneralType.Hyperbolic.Theorem 1→318 2→330 3→356 4→364
368 New.Shimura.GaloisOrbit.UniformizedModel.Basic 
369 New.Lift.FullNorm.Criterion 1→365
370 New.Curves.SharpMordell.Family.Descent 3→366
371 New.Shimura.GaloisOrbit.UniformizedModel.Value 2→368
372 New.Lift.FullNorm.Main 2→369
373 New.Shimura.GaloisOrbit.Families.FamilyThroughPair 1→371 4→322
374 New.Shimura.GaloisOrbit.UniformizedModel.DiscLifting 1→371
375 New.Shimura.ZilberPink.Quotient.Equations 
376 New.Lift.FullNorm.Rules 1→372
377 New.Corollaries.FourTerm.FermatSeptic.Derivatives 5→217
378 New.GeneralType.UniformBounds.SpreadOutFamily 
379 New.Shimura.GaloisOrbit.Families.SpreadingOut 1→373 2→374
380 New.Shimura.GaloisOrbit.UniformizedModel.Covers 1→374
381 New.Shimura.ZilberPink.Counting.Incidence 3→358
382 New.Lift.FullNorm.Curve 1→376
383 New.Lift.FullNorm.Interpolation 1→376
384 New.Lift.Height.DigitPoints 1→376 2→306
385 New.Zeta.FixedPrime.Polygon 1→16 2→376
386 New.Corollaries.FourTerm.FermatSeptic.CurveJets 2→226 3→377 4→95
387 New.Faltings.Shafarevich.GeneralType.GaloisDescent 
388 New.Shimura.GaloisOrbit.Families.AlgebraicCover 1→379
389 New.Lift.FullNorm.Shear 1→382
390 New.WittVanishing.DigitHeight.DivisorPairing 1→384
391 New.WittVanishing.DigitHeight.ProjectionsAndTails 1→384
392 New.Zeta.LocalGain 1→384
393 New.Corollaries.FourTerm.FermatSeptic.ReduceToConstants 1→386
394 New.Curves.CanonicalClass.FunctionField.FrobeniusPairing 
395 New.Curves.CanonicalClass.Cover.Basic 8→327
396 New.Shimura.GaloisOrbit.Families.CoverField 3→388 4→380 5→202
397 New.Shimura.GaloisOrbit.Families.Degeneration 4→374 5→388
398 New.Zeta.FixedPrime.Central 1→389
399 New.WittVanishing.DigitHeight.FarPencilLaw 1→390 2→187
400 New.WittVanishing.DigitHeight.Scales 4→390 5→273
401 New.Zeta.HeightUpperBound.Charts 1→376 2→392
402 New.Zeta.HeightUpperBound.QuadrantDiscs 2→392
403 New.Corollaries.FourTerm.FermatSeptic.PlaneNonzero 1→393
404 New.Curves.SharpMordell.Pair.Dictionary 
405 New.Curves.CanonicalClass.Cover.Copy 2→395
406 New.Curves.CanonicalClass.Cover.Exists 2→395
407 New.Shimura.GaloisOrbit.Families.FewBranches 3→397 4→396
408 New.Shimura.GaloisOrbit.Families.MonodromyCongruence 1→202 2→397
409 New.Zeta.FixedPrime.Swap 1→192 3→398
410 New.WittVanishing.DigitHeight.DigitUniformTuple 2→391 3→400
411 New.WittVanishing.DigitHeight.OneMoreDigit 1→391 2→400
412 New.WittVanishing.FiltrationLiouville.Main 1→400
413 New.Zeta.HeightUpperBound.Parameters 1→401
414 New.Corollaries.FourTerm.FermatSeptic.Main 1→403
415 New.Curves.CanonicalClass.Cover.Volume 2→405
416 New.Shimura.GaloisOrbit.Families.VanishingFunction 6→407
417 New.Shimura.GaloisOrbit.Families.SmallMonodromy 1→408 4→316
418 New.Zeta.FixedPrime.Orbits 1→409
419 New.WittVanishing.FiltrationLiouville.ReductionWithNoise 1→410
420 New.WittVanishing.FractionHeight.Basic 1→410 2→383
421 New.WittVanishing.FractionHeight.OneStep 1→399 2→410 3→383
422 New.WittVanishing.DigitHeight.SmallIntegers 1→410 2→411
423 New.Zeta.HeightUpperBound.ChoiceOfParameters 3→413
424 New.Zeta.HeightUpperBound.Tree.Clip 1→413
425 New.Zeta.HeightUpperBound.Tree.FamilyFibre 1→230 2→402 3→413
426 New.Zeta.HeightUpperBound.Tree.Instability 1→413
427 New.Period.GaloisImage.ShortGrading.WeylInvariant 
428 New.Curves.CanonicalClass.BranchPairing 
429 New.Shimura.GaloisOrbit.Families.GaloisDegeneration 3→407 4→417
430 New.Zeta.FixedPrime.PairingPeriodic 1→418
431 New.WittVanishing.FiltrationLiouville.OneDigit 1→305 2→419
432 New.WittVanishing.Interpolant.Defs 2→422 3→155
433 New.Zeta.HeightUpperBound.Tree.OddPullback 1→389 2→376 4→425
434 New.Zeta.HeightUpperBound.Tree.Step 2→425
435 New.Shimura.GaloisOrbit.UniformizedModel.Division 3→371
436 New.Shimura.GaloisOrbit.Families.DegeneratePlaces 1→429 2→362 3→416
437 New.Zeta.FixedPrime.MoveDigits 1→430
438 New.Zeta.HeightUpperBound.MainTerm 2→430 3→413
439 New.WittVanishing.FractionHeight.TaylorCoefficients 2→432
440 New.WittVanishing.Interpolant.Fractions 1→220 2→432
441 New.Zeta.HeightUpperBound.Tree.Wall 1→434 2→433
442 New.Curves.CanonicalClass.FunctionField.ReductionModP 3→415
443 New.Curves.CanonicalClass.NumberField.ReductionWeight 
444 New.Zeta.FixedPrime.Main 1→385 2→437
445 New.Zeta.HeightUpperBound.Cut 1→438
446 New.WittVanishing.FractionHeight.Jets 1→421 2→420 3→439
447 New.WittVanishing.FiltrationLiouville.Points 2→80 3→440 4→419
448 New.WittVanishing.Interpolant.Subrings 1→440 2→251
449 New.Zeta.HeightUpperBound.Tree.FourLines 1→441
450 New.Extras.MumfordTate.CoweightEmbedding 
451 New.Shimura.ZilberPink.Quotient.BasePoint 
452 New.Curves.CanonicalClass.NumberField.DetDegree 5→415
453 New.Curves.CanonicalClass.NodeValue.StableModel 
454 New.Zeta.HeightLowerBound.RandomVector 2→444 3→392
455 New.Zeta.HeightUpperBound.Jets 1→195 2→445 3→383
456 New.WittVanishing.FractionHeight.Main 1→440 2→446
457 New.Zeta.HeightUpperBound.Tree.Defs 1→424 2→434 3→449 4→426
458 New.Period.Crystalline.Slope 
459 New.Curves.CanonicalClass.LogTangent 1→428 2→395 3→453
460 New.Curves.CanonicalClass.NodeValue.Scheme 7→453
461 New.Zeta.HeightLowerBound.Main 2→392 3→454 4→40
462 New.WittVanishing.FiltrationLiouville.Fractions 1→456 2→412 3→447
463 New.Zeta.HeightUpperBound.Tree.FillsLevel 1→457
464 New.Zeta.HeightUpperBound.Tree.Mass 1→457
465 New.Abelian.FaltingsHeight.ZarhinHeight 3→274
466 New.Curves.CanonicalClass.ChangeOfField 3→459 4→415
467 New.Curves.CanonicalClass.Frame.Defs 2→459
468 New.Curves.CanonicalClass.FunctionField.VanishingForms 3→459
469 New.WittVanishing.FiltrationLiouville.ModPrimes 1→431 2→462
470 New.Zeta.HeightUpperBound.Tree.StepHeight 1→464
471 New.Abelian.FaltingsHeight.Stable 2→465
472 New.Period.Crystalline.Extension 3→458
473 New.Curves.CanonicalClass.NumberField.LocalBound 3→460 4→443 5→467 6→395 7→459
474 New.Curves.CanonicalClass.FunctionField.PairingDegrees 3→468 4→394
475 New.Curves.SharpMordell.PointedCurve.Defs 
476 New.WittVanishing.OneDenominator.SolutionAtPrime 1→155 2→469 3→250
477 New.Zeta.HeightUpperBound.Rigidity 1→438 2→470 3→463
478 New.Abelian.FaltingsHeight.SemistableModel 2→471
479 New.Curves.CanonicalClass.FunctionField.FrobeniusLift 5→474
480 New.Curves.SharpMordell.Family.Limit 2→366 3→475
481 New.Curves.SharpMordell.Pair.GoodReduction 3→404 4→475
482 New.Curves.SharpMordell.PointedCurve.Radius 1→475
483 New.WittVanishing.OneDenominator.ReductionToForms 2→476
484 New.Zeta.HeightUpperBound.Tents 1→31 2→445 3→477
485 New.Curves.CanonicalClass.FunctionField.KappaBound 5→442 6→479 7→466
486 New.Curves.SharpMordell.PointedCurve.AttainedRadius 2→482
487 New.Curves.SharpMordell.PointedCurve.Monodromy.FuchsianGroup 3→482
488 New.Curves.SharpMordell.PointedCurve.RadiusHeight 4→482
489 New.Curves.SharpMordell.Family.Complete 2→370 4→480
490 New.WittVanishing.OneDenominator.Negligible 2→119 3→483
491 New.Zeta.HeightUpperBound.Integers 2→455 3→484
492 New.Curves.CanonicalClass.NumberField.BelowKappa 2→485
493 New.Curves.SharpMordell.PointedCurve.PsiDivisor 3→486
494 New.Curves.SharpMordell.Family.Gauge 4→488
495 New.Curves.SharpMordell.Pair.Sections 7→488
496 New.Curves.SharpMordell.Ring.Disc 2→488
497 New.WittVanishing.OneDenominator.Rounds 1→490
498 New.Zeta.HeightUpperBound.Main 1→423 2→491
499 New.Period.Display.Line 
500 New.Curves.SharpMordell.PointedCurve.Hodge 4→485 5→493
501 New.Curves.SharpMordell.PointedCurve.Monodromy.Main 2→256 3→493 4→27 5→487
502 New.Curves.SharpMordell.Family.CotangentLine 5→370 6→494
503 New.Curves.SharpMordell.Pair.Disc 4→404 5→496
504 New.WittVanishing.OneDenominator.Main 1→497
505 New.Zeta.CastelnuovoSeveri 1→461 2→498
506 New.Period.Crystalline.Correspondence 2→472
507 New.Curves.SharpMordell.PointedCurve.Positive 1→501 2→357 3→500
508 New.Curves.SharpMordell.Family.WeilHeight 1→480 2→502 3→503
509 New.WittVanishing.Range 1→227 2→448 3→504
510 New.Zeta.RiemannHypothesis.ErrorTerms 2→505
511 New.Curves.SharpMordell.PointedCurve.HeightBound.Cone 2→507
512 New.Shimura.GaloisOrbit.Families.Main 2→509 3→436
513 New.WittVanishing.Gluing.Defs 1→237 2→238 3→509
514 New.Zeta.RiemannHypothesis.Main 2→510
515 New.Shimura.GaloisOrbit.Families.SubHodgeStructure 2→512
516 New.WittVanishing.Gluing.GluedSystem 1→513
517 New.Period.SplitPrimes.FrobeniusDensity 10→514
518 New.Zeta.Artin.Positivity 2→514
519 Theorems.Bridge.CyclotomicZeta 1→514
520 New.WittVanishing.Gluing.Pullback 1→516
521 New.Period.SplitPrimes.QuadraticField 1→517
522 New.Zeta.Artin.Dedekind 1→518
523 New.Zeta.Artin.Holomorphy 2→518
524 Theorems.Riemann 1→519
525 New.Shimura.ZilberPink.Counting.MovingForm 
526 New.WittVanishing.Main 1→520
527 New.Period.Denominator.Parabolic.CongruentConjugate 2→521
528 Theorems.Artin 2→522 3→523
529 New.Corollaries.Mordell.VanishingChain 1→314 2→526
530 New.Corollaries.Subspace.IntegralSlopes 1→526 2→140
531 New.Vojta.Abc.WittVanishingOnLine 1→526 2→106 3→249
532 New.Vojta.TangentVectors.Atlas 1→204 2→526
533 New.Vojta.TangentVectors.Hypersurface 5→526
534 New.Corollaries.Mordell.Height 1→227 4→315 5→529 6→526
535 New.Corollaries.Subspace.BoxInequality 5→530 6→526
536 New.Vojta.Abc.SlopeOne 1→531 2→117
537 New.Vojta.Abc.SlopeTwo 2→531 3→58
538 New.Vojta.TangentVectors.Box 1→532 2→283
539 New.Vojta.TangentVectors.Extrapolation 1→532 2→210 3→533
540 New.Corollaries.Mordell.PlaneCurve 2→534 3→328
541 New.Corollaries.Subspace.HyperplaneOfGap 3→535
542 New.Corollaries.Subspace.RothRidout 2→535
543 New.Vojta.Abc.Rational 1→536
544 New.Corollaries.Serre.Explicit 1→537 2→269
545 New.Vojta.TangentVectors.ChartAtPlace 1→538
546 New.Corollaries.Mordell.SpecialCurves 2→540
547 New.Corollaries.Subspace.Main 2→541
548 Theorems.Roth 1→8 2→542
549 Theorems.Abc 1→543
550 Theorems.SerreUniformity 2→544
551 New.Vojta.TangentVectors.Minima 1→526 2→539 3→545
552 New.Corollaries.PowerSum.LowerBound 4→547
553 New.Corollaries.Subspace.LinearForms 1→547
554 Theorems.Bridge.Thue 1→548
555 Theorems.Bridge.SmallRadical 1→549
556 New.Vojta.TangentVectors.Main 1→533 3→551
557 New.Corollaries.PowerSum.InjectivePolynomial 1→448 2→552
558 New.Corollaries.PowerSum.LargeIndex 3→448 4→552
559 Theorems.Bridge.Subspace 1→7 2→553
560 Theorems.Thue 1→554
561 Theorems.Bridge.CubeSubSquare 1→5 2→555
562 Theorems.Bridge.FermatEquation 1→6 2→5 3→555
563 Theorems.PrimeFactors 1→5 2→555
564 New.Corollaries.ManyTermAbc.Enlarge 2→212 3→556
565 New.Vojta.RelativeAbc 2→205 3→301 4→556
566 New.Vojta.TangentVectors.OffHypersurfaces 6→556
567 New.Corollaries.PowerSum.Recurrence.Sign 3→558
568 New.Corollaries.PowerSum.Recurrence.Zeros 3→558
569 Theorems.Subspace 1→559
570 Theorems.Bridge.Reduction 1→561
571 Theorems.Fermat 1→562
572 New.Corollaries.ManyTermAbc.Main 1→448 2→564
573 New.Corollaries.Szpiro 3→543 4→565
574 Theorems.Bridge.AbcNumberField 1→565
575 New.Corollaries.FieldCount.RigidPoints 2→566
576 New.Vojta.Foliation.FoliatedPoint 2→280 3→566
577 New.Vojta.Inequality.Projective 2→334 3→566
578 New.Corollaries.PowerSum.Recurrence.Dichotomy 3→286 4→567
579 Theorems.Skolem 1→568
580 Theorems.PerfectPowers 1→561 2→5 3→555 4→571
581 Theorems.AbcManyTerms 2→572
582 Theorems.Szpiro 1→561 4→573
583 Theorems.AbcNumberField 2→574 3→536 4→537
584 New.Corollaries.FieldCount.RelativeMinimum 3→575 4→301
585 New.Corollaries.IntegerValues.Derivations 3→575
586 New.Vojta.Foliation.Algebraicity 2→294 3→576
587 New.Vojta.Foliation.Darboux 1→300 2→576
588 New.Abelian.ThetaBound.Szpiro 2→577
589 Theorems.Positivity 1→578
590 New.Corollaries.FieldCount.UnramifiedOutside 2→584
591 New.Corollaries.IntegerValues.Fibres 2→585
592 New.Corollaries.IntegerValues.Frames 1→585
593 New.Vojta.Foliation.AlgebraicLeaves 1→586 2→302
594 New.Abelian.LangSilverman.Basic 3→588
595 New.Shimura.ZilberPink.Counting.MovingChart 1→525 2→335
596 Theorems.NumberFields 1→590
597 New.Corollaries.IntegerValues.Rigid 1→592
598 New.Corollaries.RationalValues.LogForms 2→592
599 New.Vojta.Foliation.Main 1→587 2→593
600 New.Abelian.LangSilverman.BadPlaces 3→594
601 New.Abelian.LangSilverman.GoodPlaces 3→594
602 New.Shimura.ZilberPink.Counting.CuspParameter 2→595
603 New.Corollaries.IntegerValues.Jacobian 3→591 4→247 5→597
604 New.Corollaries.RationalValues.HilbertIrreducibility 1→597
605 New.Vojta.ShortBasis.Main 1→599 2→308
606 New.Abelian.LangSilverman.Inertia 1→600 2→601
607 New.Shimura.GaloisOrbit.UniformizedModel.Tower 5→380
608 New.Corollaries.IntegerValues.Main 2→603 3→248
609 New.Corollaries.RationalValues.NoBijection 3→604 4→598
610 New.GeneralType.BigPairs.LogTensorBound 5→605
611 New.Vojta.Derivations.MinimalPolynomial 3→301 4→203 5→605
612 New.Abelian.LangSilverman.ComplexTorus 3→606
613 New.Corollaries.IntegerValues.Packing 2→608
614 New.GeneralType.BigPairs.BoundaryPrimes 1→610
615 New.GeneralType.BigPairs.DimensionInduction 1→610 2→566
616 New.GeneralType.BigPairs.SmallTensors 4→610
617 New.Vojta.Derivations.Main 2→611
618 New.Abelian.LangSilverman.ZarhinModel 3→612 5→465
619 New.Corollaries.IntegerValues.FueterPolya 1→613
620 New.Faltings.Cosets.UenoForms 2→614 3→616
621 New.Faltings.Shafarevich.ModuliHeight 3→616
622 New.GeneralType.BigPairs.Main 2→615 3→616
623 New.Mixed.Heights.LogKodaira 3→616
624 New.Curves.CanonicalClass.Frame.Existence 8→467 9→617
625 New.Vojta.Inequality.LogJacobianBound 2→617 3→577
626 New.Abelian.LangSilverman.Main 3→618 4→471
627 New.Period.GaloisImage.Hull 
628 Theorems.PolynomialMaps 1→619 2→557 3→609
629 New.Faltings.Cosets.Coset 2→620
630 New.Faltings.Cosets.OffCosets 2→620 3→615
631 New.Faltings.Shafarevich.GeneralType.SmallModel 3→621 5→387 6→378
632 New.Faltings.Shafarevich.Hypersurfaces.SmallTranslate 4→621
633 New.Corollaries.FourTerm.Main 5→622 7→414
634 New.GeneralType.Heights.General 4→614 5→622
635 New.GeneralType.Heights.IntegralPoints 3→614 4→622
636 New.GeneralType.UniformBounds.ModuliHeight 1→622 4→378
637 New.Curves.CanonicalClass.NumberField.KappaBound 4→492 5→624 6→473
638 New.Abelian.ThetaBound.Main 1→588 2→625
639 New.Corollaries.SumProduct.FewUnits 4→625
640 New.Curves.SharpMordell.PointedCurve.HeightBound.Main 4→625 5→511 6→488
641 New.Vojta.Inequality.Scheme.SmallFrames 2→176 3→625
642 New.Abelian.LangSilverman.SmallPoints 1→626
643 New.Faltings.Cosets.Main 1→629 2→630
644 New.Faltings.Shafarevich.GeneralType.Count 1→631
645 New.Faltings.Shafarevich.Hypersurfaces.Main 2→632
646 Theorems.FourTerm 2→7 4→633
647 Theorems.Bridge.VarietySize 3→634
648 New.GeneralType.Heights.Hyperbolic 1→634 2→635 3→367
649 New.GeneralType.Heights.Projective 2→634 3→635
650 New.GeneralType.UniformBounds.Theorem 3→636
651 New.Curves.CanonicalClass.Main 1→406 2→452 3→637
652 New.Curves.Shafarevich.Main 3→406 4→637 5→387
653 New.Abelian.FaltingsHeight.Main 5→638 6→471
654 New.Corollaries.SumProduct.Main 1→70 2→639
655 New.Curves.SharpMordell.Ring.HeightBound 2→640
656 New.Vojta.Inequality.Scheme.Main 1→641
657 Theorems.LangSilverman 1→642
658 New.Shimura.SiegelVariety.Basic 4→515 5→435
659 New.Faltings.Cosets.Finite 1→643
660 New.Faltings.Shafarevich.GeneralType.Main 2→644
661 New.GeneralType.Heights.Algorithm 2→648
662 Theorems.BombieriLang 1→649
663 New.GeneralType.UniformBounds.Cover 1→650
664 New.Curves.CanonicalClass.Bounds 1→651
665 New.Abelian.FaltingsHeight.SlopeSharp 6→653
666 New.Corollaries.SumProduct.Explicit 1→654
667 New.Curves.SharpMordell.Pair.HeightBound 2→503 3→481 4→495 5→655
668 New.Vojta.Inequality.Scheme.Constants 1→656
669 New.Shimura.SiegelVariety.Bounds 3→658 4→588
670 New.Faltings.Cosets.Abelian 2→659
671 Theorems.GroupsWithLogForms 1→143 2→659
672 Theorems.ShafarevichVarieties 1→660 2→645
673 Theorems.LangVojta 1→647 2→661
674 New.GeneralType.UniformBounds.Curve 2→663
675 New.GeneralType.UniformBounds.Points 2→663
676 Theorems.BogomolovMiyaokaYau 3→664
677 Theorems.FaltingsHeight 2→478 3→665
678 Theorems.SumProduct 2→666
679 New.Curves.SharpMordell.Main 1→508 2→489 3→667
680 Theorems.Vojta 3→340 4→668
681 New.Shimura.CMTorsion.Antilinear 2→354 4→669
682 Theorems.Faltings 2→671 4→670
683 Theorems.Bridge.Curves 5→540 6→674
684 Theorems.UniformBombieriLang 1→675
685 Theorems.SharpMordell 1→679
686 New.Shimura.CMTorsion.Gluing 2→681
687 Theorems.Mordell 1→683 2→7 3→546
688 Theorems.Shafarevich 1→683 2→570 3→652
689 New.Shimura.GaloisOrbit.Isolated 
690 Theorems.Bridge.PureShimura 
691 New.Shimura.CMTorsion.Main 3→686
692 Theorems.Examples 1→687 2→580 3→524 4→548
693 Theorems.Siegel 1→9 2→687
694 New.Shimura.SmallForms.WronskianPowers 
695 Theorems.Bridge.DatumIso 1→690
696 Theorems.Bridge.SiegelModuli 1→690
697 Theorems.Torsion 3→691
698 Theorems.Bridge.ModularCurve 1→695 2→696
699 New.Shimura.GaloisOrbit.Descent 2→689
700 New.Period.Denominator.Parabolic.TwoLattices 
701 Theorems.Sanity 2→662 3→683 4→10 5→218 6→15 7→698 8→348 9→219 10→647 11→340 18→664 19→668
702 New.Shimura.SmallForms.JetProducts 
703 New.Shimura.GaloisOrbit.SmallSlice 5→515 6→607 7→699
704 New.Period.GaloisImage.Functoriality 2→699
705 New.Shimura.SmallForms.SmallBase 
706 New.Period.GaloisImage.ShortGrading.Part 
707 New.Shimura.CanonicalTower.LevelDetection 
708 New.Mixed.ThetaModel.CentralQuotient 
709 New.Shimura.SmallForms.Model.Size 2→705
710 New.Shimura.SmallForms.SmallTestValues 6→705
711 New.Period.GaloisImage.ShortGrading.CartanCentralizer 6→706 7→427
712 New.Period.GaloisImage.ShortGrading.NonzeroDegreeIdeal 4→706
713 New.Shimura.ZilberPink.Counting.QuotientsOfForms 3→602
714 New.Mixed.Dichotomy.InvariantMetric 
715 New.Mixed.Descent.Basic 2→708
716 New.Shimura.SmallForms.Deformation.Defs 3→710 4→694
717 New.Shimura.SmallForms.SmallRelations 4→710
718 New.Period.AlgebraicPoint.InnerMarking 
719 New.Extras.MumfordTate.IntegralCocharacter 2→450 3→711
720 New.Shimura.ZilberPink.Counting.TameNearCusp 1→602 2→713 3→358
721 New.Shimura.SmallForms.Deformation.Cones 4→716 5→717
722 New.Period.ToralLift.SmallTorus 
723 New.Period.Denominator.Envelope.ResidueCharZero 
724 New.Shimura.ZilberPink.Counting.TameOnSiegelSet 2→709 4→720
725 New.Shimura.SmallForms.Deformation.Existence 2→721
726 New.Period.Denominator.Envelope.BorelTits 4→723
727 New.Period.Translates.SliceIsogeny.SliceCount 4→352 5→724
728 New.Shimura.SmallForms.Deformation.Family 2→725
729 New.Shimura.SmallForms.Deformation.Transition 2→728
730 New.Shimura.SmallForms.Deformation.Rigidity 3→725 4→729 5→705 6→710
731 New.Shimura.SmallForms.Main 2→730
732 New.Shimura.SmallForms.Model.Values 3→709 4→731
733 New.Shimura.SmallForms.SmallWronskians 2→731 3→694
734 New.Shimura.SmallForms.Model.Existence 1→732
735 New.Shimura.CanonicalTower.Small 2→707 3→607 4→734
736 New.Shimura.CanonicalTower.SpecialEquations 4→734
737 New.Shimura.SmallForms.JetProductPolynomials 2→734 3→705 4→702
738 New.Shimura.CanonicalTower.LevelCover 1→707 4→705 5→735
739 New.Shimura.CanonicalTower.Graph 5→736
740 New.Shimura.CanonicalTower.EffectiveProperness 2→738
741 New.Shimura.CanonicalTower.Existence 1→707 9→739 10→735
742 New.Shimura.CanonicalTower.Szpiro 3→622 5→739 6→368 7→733 8→734
743 New.Shimura.CanonicalTower.QuasiSplit 1→741 2→705
744 New.Extras.ArithmeticQuotients 1→741 2→742
745 New.Shimura.CanonicalTower.EffectiveTower 2→736 3→741 4→740 5→738 6→742 7→703 8→380 9→709
746 New.Shimura.ZilberPink.Geometry 4→739 5→735 6→741 7→743 8→724
747 New.Mixed.ThetaModel.Bounded 6→745
748 New.Period.Defs 8→736 9→745
749 New.Shimura.CanonicalTower.Theta 2→669 3→745 4→739 5→735 6→709
750 New.Shimura.ZilberPink.OptimalPoints 2→381 3→746
751 New.Mixed.ThetaModel.Uniformized 4→747 5→368
752 New.Period.AlgebraicPoint.Coordinates 1→739 2→735 3→699 7→748
753 New.Period.IntegralModel.GoodPrimes.Small 7→748
754 New.Period.TransfersVanishing 1→748
755 New.Mixed.Counting.Tameness 4→358 5→747 7→724 8→749
756 New.Period.IntegralModel.Different 
757 New.Mixed.Dichotomy.LevelCovers 1→435 2→380 3→751
758 New.Mixed.ThetaModel.Moderate 4→751
759 New.Period.AlgebraicPoint.Height 2→752
760 New.Period.IntegralModel.Component 1→707 8→703 14→753 17→718
761 New.Period.IntegralModel.GoodPrimes.AwayFromBoundary 3→753 5→738
762 New.Period.IntegralModel.GoodPrimes.Smooth 3→753 4→740
763 New.Period.JetConditions.HeckeValues 4→754
764 New.Mixed.ThetaModel.DiscGrowth 2→758
765 New.Mixed.ThetaModel.Torsion 3→747 5→759
766 New.Period.AlgebraicPoint.SplittingExtension 1→743 3→759
767 New.Period.IntegralModel.EtaleTower 2→760 3→756
768 New.Period.IntegralModel.Frobenius.ExtremalNeighbour 2→756 5→760
769 New.Period.IntegralModel.GoodPrimes.Fibre 3→762
770 New.Period.JetConditions.UpperBound 3→763
771 New.Period.Translates.AuxiliaryForms.ProductChart 3→763
772 New.Period.Translates.AuxiliaryForms.Translate 2→748 3→759 4→763 5→734
773 New.Mixed.Counting.PolynomialArc 1→764
774 New.Mixed.ThetaModel.Effective 1→708 4→751 6→765 7→724 8→749
775 New.Period.IntegralModel.Frobenius.GenericPoint 3→768
776 New.Period.IntegralModel.GoodPrimes.Main 8→760 9→756 10→761 11→769 12→741
777 New.Period.JetConditions.LowerBound 3→770
778 New.Period.Translates.AuxiliaryForms.ChartRing 2→333 3→772
779 New.Period.Translates.AuxiliaryForms.DiagonalJets 1→770 2→771 3→772
780 New.Period.Translates.AuxiliaryForms.HeckeCore 2→772 3→770 4→707
781 New.Period.Translates.AuxiliaryForms.Rotation 3→770 4→343 5→772
782 New.Period.Translates.SliceIsogeny.Hypersurfaces 5→772 6→770
783 New.Mixed.Heights.FibreArcs 2→773 3→623
784 New.Mixed.Descent.Arithmetic 1→715 3→774
785 New.Mixed.Dichotomy.LevelLattice 1→714 2→757 3→774 4→764
786 New.Mixed.ThetaModel.Heisenberg 1→774
787 New.Period.IntegralModel.Frobenius.Differential 2→190 3→775
788 New.Period.IntegralModel.Frobenius.HasseForm 2→775
789 New.Period.Translates.AuxiliaryForms.ExponentialHeight 1→733 2→778
790 New.Period.Translates.SliceIsogeny.LeastSlice 3→727 4→782
791 New.Mixed.Heights.Szpiro 3→614 4→615 5→783 6→774
792 New.Mixed.Counting.Points 1→764 2→755 3→381 4→784 5→773
793 New.Mixed.Dichotomy.Family 1→757 2→785 3→703
794 New.Period.IntegralModel.Frobenius.Congruence 1→788 2→787
795 New.Period.Translates.AuxiliaryForms.Coordinates 2→789
796 New.Mixed.Dichotomy.DegenerationDescends 1→784 3→793 4→703
797 New.Period.IntegralModel.Frobenius.CanonicalLift 1→794
798 New.Period.Translates.AuxiliaryForms.Interpolation 2→332 3→795
799 New.Mixed.Dichotomy.Main 1→784 2→796
800 New.Period.IntegralModel.Frobenius.Ordinary 3→767 4→797
801 New.Mixed.Dichotomy.Transcendental 2→799
802 New.Period.IntegralModel.Frobenius.Rigidity 1→800
803 New.Period.IntegralModel.Frobenius.Main 1→802
804 New.Period.IntegralModel.Norm 1→802 2→768 3→776
805 New.Period.AlgebraicPoint.Continuity 1→754 2→804 3→766 4→704
806 New.Period.IntegralModel.PrimeToPHecke 3→804
807 New.Period.GaloisImage.Unramified 1→766 2→805 3→517 4→759
808 New.Period.JetConditions.Defs 3→805 5→763
809 New.Period.ToralLift.Basic 4→517 5→805
810 New.Period.Display.DeRhamPrime.Defs 7→806 8→754
811 New.Period.GaloisImage.Tate 3→807 4→704 5→759
812 New.Period.Translates.AuxiliaryForms.AuxiliaryFamily 1→780 2→808 3→777
813 New.Period.Translates.AuxiliaryForms.Jets 1→798 2→779 3→781 4→808
814 New.Period.Translates.Determinant.Liouville 7→754 8→808 9→741
815 New.Period.Display.DeRhamBundle 3→810
816 New.Period.Display.DeRhamPrime.Basis 1→810 2→776 3→737
817 New.Period.Display.HodgePart 1→810
818 New.Period.GaloisImage.AdjointCover 1→811
819 New.Period.GaloisImage.Envelope 1→811 2→627 5→712
820 New.Period.Translates.AuxiliaryForms.Main 3→766 4→812 5→789 6→813 7→705 9→707
821 New.Period.Translates.Determinant.Main 1→814
822 New.Period.Display.Link 1→815
823 New.Period.Display.DeRhamPrime.SplitPoint 2→816 3→815
824 New.Period.Translates.Defs 1→814 3→820
825 New.Period.Display.FrobeniusStructure 4→822 5→803
826 New.Period.Display.DeRhamPrime.Existence 2→823
827 New.Period.Translates.Components.Descent 2→824
828 New.Period.Translates.SliceIsogeny.Colour 1→824
829 New.Period.Display.CanonicalSubgroup 2→825
830 New.Period.Display.Inner 2→825
831 New.Period.Translates.Components.Local 4→827
832 New.Period.Translates.SliceIsogeny.DeterminantOnPowers 1→820 2→821 3→828 4→782
833 New.Period.Crystalline.PeriodPoint 3→817 4→830
834 New.Period.Display.Points 1→817 2→830
835 New.Period.Translates.Components.ToralMatrix 1→831 2→712
836 New.Period.Crystalline.Igusa 4→833
837 New.Period.Display.Spreading 2→499 3→834
838 New.Period.Crystalline.Gauss 1→506 2→836
839 New.Period.Display.FrobeniusIsogeny 1→829 2→837
840 New.Period.Crystalline.Main 1→246 2→838
841 New.Period.Crystalline.Isogeny 2→840 3→837
842 New.Period.Display.IsogenyClass 1→841 2→839
843 New.Period.GaloisImage.HodgeTate.AtPrime 3→841
844 New.Period.Display.Transfer 4→842 5→804
845 New.Period.ToralLift.SelfIsogeny 1→842
846 New.Period.ToralLift.FewPoints 2→844 3→770
847 New.Period.Display.HasReductionAt 1→845 2→826 3→752
848 New.Period.ToralLift.CommonTorus 1→845 2→722
849 New.Period.ToralLift.Pigeonhole 3→846 4→845
850 New.Period.ToralLift.RationalLift 3→844 4→848
851 New.Period.ToralLift.SmallLift 3→809 4→849 5→850
852 New.Period.ToralLift.Main 1→851 2→847
853 New.Period.GaloisImage.CompatibleSystem 1→718 2→811 3→852
854 New.Period.GaloisImage.Frobenius 1→818 2→853
855 New.Period.Denominator.SmallEnvelope.Stabilizer 6→854
856 New.Period.GaloisImage.HodgeTate.Main 1→852 2→854 3→843
857 New.Period.Denominator.CrudeDenominator 1→855 2→856 3→718 4→805 5→819 6→831
858 New.Period.Translates.FarFromCommuting.CrudeIdeal 3→517 4→857
859 New.Period.Translates.Mark 1→857 2→835
860 New.Period.Translates.FarFromCommuting.Minors 1→858 2→303
861 New.Period.Translates.SliceIsogeny.NearlyCommutes 2→859 3→790 4→832
862 New.Period.Translates.FarFromCommuting.Criterion 2→860 3→627
863 New.Period.Denominator.SmallEnvelope.Expansion 1→857 2→712 3→711 4→862
864 New.Period.Translates.FarFromCommuting.FixedSimpleIdeal 3→828 4→819 6→858 7→862
865 New.Period.Denominator.SmallEnvelope.LeastSmallSubspace 1→864
866 New.Period.Translates.FewLattices.Adapted 1→718 2→805 3→862 4→864 5→835
867 New.Period.Translates.SliceIsogeny.Main 2→864 3→861
868 New.Period.Translates.FewLattices.CrudeSlice 1→867 2→866
869 New.Period.Translates.FewLattices.Main 2→868
870 New.Period.Denominator.SmallEnvelope.FixedIdeal 1→718 2→869
871 New.Period.Translates.FewLattices.CommonDenominator 1→869
872 New.Period.Translates.FewLattices.DegreeDivisibility 1→521 2→871 3→869
873 New.Period.Denominator.Envelope.DisjointSupports 1→872
874 New.Extras.MumfordTate 2→719 3→873 4→856
875 New.Period.Denominator.Envelope.Existence 1→711 2→718 3→805 6→873
876 New.Period.Denominator.Envelope.OrbitNearParabolic 1→875 2→726
877 New.Period.Denominator.SmallEnvelope.SmallHull 1→875 2→863 3→870 4→865 5→871 6→869
878 New.Period.Denominator.SmallEnvelope.Main 1→877 2→855 3→876
879 New.Period.Denominator.Torus.SelfNormalizing 3→878
880 New.Period.Denominator.Torus.AdaptedLift 1→879 2→718 3→805 5→706 6→871
881 New.Period.Denominator.Torus.Existence 1→880
882 New.Period.Denominator.Torus.PlaceIndependence 1→880
883 New.Period.Denominator.Parabolic.PreservedParabolic 1→882 2→876
884 New.Period.Denominator.Parabolic.SmallOrbit 1→883 2→869
885 New.Period.Denominator.Parabolic.ModulusBound 1→700 2→527 3→884
886 New.Period.Denominator.Main 1→881 2→885 3→699
887 New.Period.Main 1→854 4→759 5→886 6→739 7→735
888 New.Mixed.Heights.PeriodBound 3→784 4→758 5→887
889 New.Shimura.ZilberPink.Main 3→887 4→749 5→750
890 New.Mixed.Heights.NoDescent 1→792 2→799 3→791 4→888
891 New.Shimura.ZilberPink.Quotient.Models 3→889 4→375
892 New.Shimura.ZilberPink.Quotient.Weight 2→739 3→889 4→451
893 New.Mixed.Optimal 2→801 3→890
894 New.Shimura.ZilberPink.Quotient.Heights 1→891 2→892
895 New.Mixed.Quotient.Model 3→786 5→893
896 New.Mixed.Quotient.Series 3→895
897 New.Mixed.Quotient.Forms 1→896
898 New.Mixed.Quotient.FewForms 1→897
899 New.Mixed.Quotient.Weight 2→898
900 New.Mixed.Quotient.Uniform 1→899
901 New.Mixed.Quotient.ChangeOfGroup 2→900
902 New.Mixed.Quotient.Heights 2→901 3→375
903 New.Mixed.Quotient.Main 1→902
904 Theorems.ZilberPink 2→903 3→894
905 Theorems.All 1→549 2→583 3→581 4→571 5→580 6→563 7→646 8→678 9→582 10→524 11→528 12→596 13→548 14→560 15→569 16→579 17→589 18→628 19→687 20→685 21→693 22→688 23→676 24→680 25→662 26→684 27→673 28→672 29→682 30→671 31→697 32→550 33→677 34→657 35→904 36→701 37→692
```
</details>

### Interpreting the tiers

* **P = PURE_MATHLIB_STRONG** (69). The public proposition is stated directly with standard objects. A legitimate restriction, e.g. asymptotic FLT, stays in the name and scope. P does not upgrade the result to a more ambitious conjecture. Nonvacuity means the setting is real and the assertion has content, never a demand that a forbidden configuration exist. For instance Fermat finiteness and a zero implication are meaningful even if a particular solution set is empty.
* **F = CUSTOM_DEF_FAITHFUL** (140). The definition has a direct mathematical reading and a construction, test case or elementary witness below. This concerns the stated version. I do not infer equivalence to every geometric convention. Some F rows use only a transparent numeral or encoding.
* **W = CUSTOM_DEF_RESTRICTED_OR_WEAK** (78). An additional model, unresolved dictionary, restricted class, quantitative input or possible default value matters for the intended reuse. W includes strong results in restricted settings. It does not assert a counterexample. Sanity rows are judged as tests of their literal predicate, separately from any conjecture they test.

The ledger gives the implementation and Check line of **each** declaration below. The following are the reasons for the tiers, with counter-tests for the most dangerous definitions.

### Arithmetic and analysis

* **Abc, AbcNumberField, AbcManyTerms.** P `abc`, `abc_explicit`, `abc_finite`, `abc_int` (Statements.lean:68,76,83,90). Positive coprime inputs include every (1,b,b+1). P `abc_numberField`, `abc_numberField_of_finrank_le`, `unit_equation_finite` (Statements.lean:112,123,179) use actual valuations, heights and S-units. For x=2 over ℚ use the prime 2, and for a=b=1 use the two units 1/2. The degree cap precedes the constant in the second version. F `abc_numberField_explicit`, `abc_numberField_relative`, `abc_numberField_all_degrees`, `abc_numberField_all_degrees_two` (Statements.lean:136,148,160,171) use D/NumberField/Radical.lean:18,27,36, the normalized log norm sum for nonunits of x or x−1. Nonzero x and x−1 have finite support. The infinite-sum default 0 cannot be used to infer an estimate for arbitrary infinite sets. T/Bridge/AbcNumberField.lean:27 `logHeight₁_le_sum` connects conventions. P `abc_many_terms` (Statements.lean:200) uses a joint gcd. F field versions (Statements.lean:210,226) count valuation disagreements. N/Corollaries/ManyTermAbc/Main.lean:105–121 `logHeight_le_of_sum_eq_zero` proves finiteness by the singleton subsum test, then finite union. The tuple of n ones and −n works.
* **Fermat, PerfectPowers, PrimeFactors.** P throughout. `eventually_fermatLastTheoremFor` and `fermatLastTheoremFor_of_lt` (Statements.lean:247,253) give a tail, the latter above 2^(2^89)+6. `fermat_catalan`, `generalized_fermat`, `beal_finite` (Statements.lean:261,271,281) count powered values. With 1 allowed, exponent multiplicity is a different problem. For example 1+2³=3² admits arbitrarily large exponents on 1. `pillai` excludes (2,2), while `pillai_perfect_powers` counts base/exponent quadruples for a fixed positive difference (Statements.lean:297,306). `hall` loses ε, `mahler_waring` is an eventual integer inequality (Statements.lean:314,330). `infinite_non_wieferich` gives infinitude, `powerful_triples_finite` and `brocard_finite` only finiteness. `erdos_woods_finite` uses three consecutive supports, `erdos_woods` existential length (Statements.lean:346,353,359,365,372).
* **FourTerm.** P `fermat_surface_finite` (Statements.lean:389) quantifies over Mathlib projective space over every number field, N=7 or N≥9, with pair cancellations removed. Take coefficients (1,1,1,−3) and point (1,1,1,1). F `fermat_surface_effective`, `four_term_height_le` (Statements.lean:400,417) use D/NumberField/Radical.lean:27. The former has nonzero coefficients, the latter finite S. The latter allows one zero coordinate, since a ratio involving zero gives log order 0 in this encoding (Statements.lean:411–417). Do not assume all ratios are units.
* **SumProduct.** P `erdos_szemeredi`, `erdos_szemeredi_iterated` (Statements.lean:438,446) on integer finsets. F `erdos_szemeredi_explicit`, `erdos_szemeredi_three_sets` (Statements.lean:456,468) on number fields. D/Size/Tower.lean:14–16 defines iterated powers of two with no opaque constant. Nonempty intervals excluding 0 qualify for arbitrarily large N. Three sets need only be bounded by N. Zero is forbidden in A and C alone. No uniform conclusion for all real finite sets follows as the field degree increases.
* **Szpiro.** P `szpiro_semistable` and `exists_globallyMinimal` (Statements.lean:510,552). Coprimality is literal, e.g. y²+y=x³−x has Δ=37 and c₄=48. F `szpiro`, `szpiro_explicit`, field and j variants (Statements.lean:491,501,560,572,581). D/EllipticCurve/Invariants.lean:32–57 uses local minimal equations and tame exponents 0,1,2. A smaller conductor makes this upper bound demanding. Δ≠0 or ellipticity excludes the singular default. W for height and Tamagawa variants (Statements.lean:518,526,535,544). D/EllipticCurve/Invariants.lean:67–74 defines the period-area normalization and :81–96 takes a generated subgroup's index, with 0 possible for infinite index and 1 for an unsupported infinite product. No identification of these choices with all standard local definitions is assumed.
* **Riemann and Artin.** P `riemannHypothesis` (Statements.lean:600) is literally `_root_.RiemannHypothesis` (Mathlib/NumberTheory/LSeries/RiemannZeta.lean:185 under .lake/packages/mathlib). P `generalizedRiemannHypothesis` (Statements.lean:606) tests Mathlib `χ.LFunction` for every nonzero modulus including 1. The apparent continuation loophole in `extendedRiemannHypothesis` (Statements.lean:614) is closed by `extendedRiemannHypothesis_entire` and `exists_continuation_dedekindZeta` (Statements.lean:627,634). The entire function agrees with (s−1)ζ on Re s>1. Its zero implication covers Re s>0 including s=1. T/Bridge/CyclotomicZeta.lean:96,134 passes from a product to an individual factor.
* F `artin_holomorphy`, `artin_holomorphy_riemannHypothesis`, `exists_isArtinEulerFactor` (Statements.lean:653,667,678). D/NumberField/ArtinLFunction.lean:22,33 takes an actual prime above v, arithmetic Frobenius and determinant on inertia invariants. Existence at every v allows choice of a family. For the trivial line the factor is 1−z. A nontrivial quadratic character of a quadratic extension gives the irreducible test. The determinant convention on infinite-dimensional spaces is immaterial to :653 and :667 because both require finite dimension. The latter regularizes by the exact invariant dimension. P `dedekind_conjecture` and `brauer_conjecture` (Statements.lean:687,698) assert entire interpolation of the stated zeta quotients on Re s>1, even though the former has no Galois assumption.
* **NumberFields.** P `classGroup_torsion_le` (Statements.lean:718) uses a fixed positive l, actual class group and bounded degree. The group is finite for number fields, and the identity is always counted. F :725 and field counts Statements.lean:733,739,751,758,766,772,780,787. D/NumberField/Subfield.lean:14,28 takes finite subfields in a fixed closure and the cycle index on embeddings. ℚ and quadratic subfields are test objects. The bound on every finite subcollection implies the same global cardinal bound by selecting any putative excess. `malle_upper_bound` has ε slack, no asymptotic or lower bound.
* **Roth, Subspace, Thue.** All P (Statements.lean:805,812,819,830,845,856,880,899,913,936). Use √2 and X²−2 for Roth, an empty S or {2} for Ridout, X³−2 with m=1 for Thue. For the subspace test, coordinate forms and nonzero vectors on coordinate hyperplanes make the product zero even at arbitrarily large heights. `schmidt_subspace_effective` at Statements.lean:946–953 returns a nonzero normal y depending on x, of log height divided by d at most 4^n(n+1)²(1+η). This gives a finite search space over fixed K. It does not itself enumerate the solutions in each hyperplane. `ridout_effective` uses q≠0, y≥den(q) and a lower threshold for log y including the log primes (Statements.lean:856–865).
* **Skolem and Positivity.** P `skolem_decidable` and `skolem_mahler_lech` (Statements.lean:971,990) have no simple-root hypothesis. The first is `ComputablePred` on two integer lists with zero padding. F `skolem_explicit`, `skolem_mahler_lech_explicit`, `skolem_mahler_lech_computable` (Statements.lean:979,997,1008) use tower arithmetic or D/Recurrence.lean:24 `toLists`, which records coefficients and the first k terms. E.g. u(n)=1+(−1)^n has both zeros and nonzeros and satisfies u(n+2)=u(n). F for the stated simple and order≤5 results (Statements.lean:1027,1036,1047,1057,1067), each with nonzero constant coefficient. W for the extra tame or dominant promises (Statements.lean:1079,1090,1102,1115,1129,1172). D/Recurrence.lean:38,44,77,83,93,102,108 enforces a genuine exponential polynomial with nonzero terms, distinct bases and a separate nondegeneracy test. The critical six-root shape is singled out. L=0 would make the tame predicate automatic, but :1079 requires L>0. Constant 1 works at L=1. The representation is supplied by `exists_classForm` and the factorial modulus by `classForm_isNondegenerate` (Statements.lean:1142,1149).
* **PolynomialMaps.** All P (Statements.lean:1190–1265). `fueter_polya_conjecture` concerns real coefficients and bijection on the natural quadrant. `bijOn_cantor_pairing` gives a witness. `not_bijective_eval_rat` coexists with `exists_injective_eval_rat` and the explicit `injective_pow_add_three_mul_pow` for odd n≥2^(2^(2^324)). N/Corollaries/PowerSum/InjectivePolynomial.lean:29,66 uses high-power cancellation. None of these statements quantifies over orbits.

### Geometry, heights and unlikely intersections

* **Mordell.** F `mordell` through `mordell_effective` (Statements.lean:1277–1349). D/Curve/Basic.lean:29,57,62,65 requires a proper geometrically integral smooth relative curve and defines points as sections and genus by regular differentials. `riemannRoch_genus`, `genus_eq_of_isBaseChange`, `exists_isStable` (Statements.lean:3223,3238,3366) test the genus and exhibit a genus≥2 example over ℚ. D/Curve/PlaneModel.lean:21,31 requires actual irreducibility, transcendental first coordinate and generation. Statements.lean:3187,3204 supplies models. `mordell_uniform_explicit` gives ack 11 (g+d+1). In `mordell_uniform_strong` the cutoff depends on g alone but the finite exceptional isomorphism list depends on K (Statements.lean:1292,1302). P plane, superelliptic, hyperelliptic and Fermat forms (Statements.lean:1354,1366,1381,1391,1404,1412). The inequality 2N<(N−1)deg f is sufficient. T/Examples.lean:43–45 instantiates y²=x⁵−2.
* **SharpMordell.** F `sharp_mordell`, `sharp_mordell_families`, `sharp_mordell_explicit` (Statements.lean:1439,1450,1468). D/Curve/Pair.lean:36,61,69,77 marks a rational point away from a reduced divisor, includes both in good reduction and adds the discriminant. D/Curve/Family.lean:151,175 and DiscHeight.lean:119,129 require a family height or an infimum. The finite covering families, comparison, GLB and finite bad set at Statements.lean:1450,1517,1523,1546 prevent the main vacuities. A punctured line with three distinct rational marks and a fourth point is a test. W `sharp_mordell_explicit_family` keeps a family constant, `sharp_mordell_discs` drops stability but gives only disc existence, and `sharp_mordell_pluricanonical` needs local sections, mass, integrality and finite support (Statements.lean:1458,1479,1496–1509).
* **Siegel and Shafarevich.** F `siegel`, `siegel_effective` (Statements.lean:1576,1592) use the actual poles on the smooth model and 2g+#poles>2. The once-punctured smooth cubic y²=x³−x qualifies. P `siegel_hyperelliptic`, `siegel_elliptic`, `siegel_elliptic_int` (Statements.lean:1609,1618,1625) use S-integers or integer points. F `shafarevich`, `shafarevich_effective` (Statements.lean:1643,1656) fix K,S,g. D/Curve/Basic.lean:78,84 and `exists_isGoodOutside` (Statements.lean:3213) ensure finite S exists. P `shafarevich_elliptic` (Statements.lean:1669) uses actual local minimal models and variable changes.
* **BogomolovMiyaokaYau.** W (Statements.lean:1697,1714,1731,1746,1760). `bogomolov_miyaoka_yau` bounds normalized hodgeDegree₂−hodgeDegree₁ with coefficients 2g−2+ε and 3+ε on log discriminant and weighted bad primes. Local nodal models with prescribed node ceilings and a stable model after extension are inputs. Theorems about arbitrary smooth complex surfaces cannot be substituted. D/Curve/Nodal.lean:72,97,123 and Arakelov.lean:94,113,122 encode the local model, stability, thickness and degrees. `isModel_iff_fibres`, `exists_isModel_localRing`, `isThick_spec`, `hodgeDegree_spec`, `exists_isStable` (Statements.lean:3248,3260,3271,3340,3366) give local tests, finiteness, positive finite norms and at least one example. They do not construct every required model from arbitrary input.
* **Vojta.** F `vojta`, `vojta_truncated`, `vojta_all_degrees` (Statements.lean:1786,1801,1817). D/Variety/SmoothProper.lean:43,73,104,126,136,141 encodes smooth proper integral schemes, points, local Cartier equations, bigness, canonical and crossings conditions. D/Variety/WeilFunction.lean:44,58,64,73 requires uniform local bounds away from support. Its finsums could otherwise return zero. `exists_isWeilFunction`, `finite_setOf_weilFunction_ne_zero`, `proximity_add_truncatedCount_le_height`, `exists_abs_height_sub_height_le` (Statements.lean:3372,3383,3392,3401) control precisely this. `exists_projectiveLine_vojta_terms` (Statements.lean:3454–3470) exhibits the punctured line, identifies off-boundary points and compares all three terms with abc. A proper closed set there cannot contain all rational parameters. Z precedes S, the functions and F. C can depend on S and the functions. W `vojta_explicit` (Statements.lean:1843–1856) demands a presentation, moduli and divisibility. Statements.lean:3411,3418,3426 give existence and properness.
* **BombieriLang and UniformBombieriLang.** F `bombieri_lang`, `bombieri_lang_strong` (Statements.lean:1877,1889). D/Variety/Projective.lean:25,54,59 requires a relevant homogeneous prime ideal and nonzero coordinates. D/Variety/GeneralType.lean:31,60,73 tests regularity at every divisorial valuation of one nonzero pluriform and its multiples by a transcendence basis. The weak version finds G after L, vanishing on all points. The strong version fixes G before all finitely generated extensions and gives finiteness off it. A point satisfies general type, explaining the positive-dimension guard in the weak form. W for size-specific estimates at Statements.lean:1905,1920 (D/Size/Polynomial.lean:25,32,38). `exists_chart_size` at :1935 addresses availability. F `bombieri_lang_uniform`, `bombieri_lang_uniform_explicit`, `bombieri_lang_uniform_cover` (Statements.lean:1959,1971,1984). D/Variety/Affine.lean:27,35 requires bounded defining degrees and for dominance a generic point with equal vanishing ideal and a transcendental general-type subfield. The cover version accepts arbitrary closed inputs. `exists_fermatCurve_isGeneralType`, `not_isGeneralType_projectiveSpace`, `dominatesGeneralType_cone` (Statements.lean:3523,3532,3541) supply positive, negative and affine tests. W `bombieri_lang_uniform_count` at :2000 asks for every generic subvariety over every extension, a much stronger input. A line inside X kills this test even when X itself is of general type.
* **LangVojta.** F `lang_vojta`, `lang_vojta_strong` (Statements.lean:2025,2045) in the generic-point and valuation formulation D/Variety/GenericPoint.lean:34,43,55 and LogGeneralType.lean:26,41. A boundary containing every divisor could trivialize the log condition. Test the complement separately. `isLogGeneralType_projectiveLine_three_points` and `isLogGeneralType_empty_iff_isGeneralType` (Statements.lean:3514,3473) anchor nontrivial examples. W for the size, special-set, hyperbolic and computability forms (Statements.lean:2068–2210). D/Variety/Hyperbolic.lean:23,31,44 tests entire lifts and disc chains in punctured cones. `not_isBrodyHyperbolic_projectiveLine` and `isHyperbolicModulo_of_isBrodyHyperbolic` (:3479,3485) test this vocabulary. Do not silently change to an arbitrary analytic presentation.
* **ShafarevichVarieties.** W (Statements.lean:2227–2346). D/Variety/Hypersurface.lean:27,37 requires a smooth form over the valuation ring after scalar and linear change. D/Variety/SmoothProjective.lean:73,87,103,143,149,156,163 fixes embedded complexity and distinguishes birational, isomorphic, semiample and canonically polarized. `shafarevich_generalType` gives birational representatives, while `shafarevich_canonicallyPolarised` and `shafarevich_minimalSurfaces` give isomorphism under stronger assumptions (:2263,2307,2330). `fermatHypersurface_hasGoodReduction`, `projectiveSpace_isSmoothVariety`, `exists_isGenericZero` (:3639,3648,3656) test parts of the interface.
* **Faltings and GroupsWithLogForms.** F `faltings`, `faltings_finite` (Statements.lean:2365,2374). D/AbelianVariety/Basic.lean:32,60,68 is a proper geometrically integral Mathlib group object, with actual points. ClosedEmbedding.lean:24 defines membership. Take the whole variety or a single rational point. Positive-dimensional objects exist by :2717. Finiteness needs no infinite geometric subgroup translate. W `mordell_lang` (Statements.lean:2387) has Γ.FG over the algebraic closure. W effective versions (:2403,2420) use coordinate data, with existence checks :2438,2445,2455. W `faltings_logForms` and variants (:2492,2513,2537) require chart, boundary and group hypotheses. D/AbelianVariety/GroupWithLogForms.lean:48,80–92,109 encodes additivity of logarithmic derivatives and a separate closedness predicate. `exists_groupWithLogForms_abelianVariety` and `exists_groupWithLogForms_multiplicative` (:2466,2561) supply substantive models including (1,t,t⁻¹).
* **Torsion, SerreUniformity.** P `torsion_conjecture` (Statements.lean:2581) states a cardinal bound directly for morphisms to proper geometrically integral group objects. The identity group works, and :2717 supplies all positive dimensions. F `torsion_conjecture_explicit` (:2591) uses the additive wrapper with (d+1)^ack(6,g+9). W `torsion_conjecture_cm` (:2601) uses D/NumberField/CMNumbers.lean:18, commutation with conjugation under every complex automorphism. Statements.lean:2608,2614 give roots of unity and totally real or CM fields. The reverse field identification is expressly unproved there. W `serre_uniformity`, `serre_uniformity_explicit`, `serre_uniformity_rat` (:2634,2645,2657) use D/EllipticCurve/GaloisAction.lean:22,27,37, a complex period-lattice CM test. An endomorphism-ring equivalence would need a bridge. At the explicit threshold the determinant-one case is unconditional in ramification, full GL requires p unramified by that clause. The rational threshold is vastly above 37.
* **FaltingsHeight, LangSilverman.** F `height_conjecture`, `height_conjecture_explicit`, `height_conjecture_sharp` (Statements.lean:2681,2704,2717) in their stated inertia convention. D/AbelianVariety/Basic.lean:158,169 tests inertia on prime-to-place torsion, with the abelian-scheme equivalence explicitly left open in this file. D/AbelianVariety/FaltingsHeight.lean:124,131,137 uses two infima. Statements.lean:2733,2741,2750,2783 supply form, field, degree and GLB. Sharpness at :2717 rules out a uniformly zero height. W for additional model comparisons :2691,2764,2793,2806. W `lang_silverman` and related quantitative forms (:2834–2906) require a specified embedding and field in ℚ̄, with density, generation, infinite order or rank depending on the claim. D/AbelianVariety/CanonicalHeight.lean:29,39,46,53 defines endomorphism generation, height, limit and determinant. Statements.lean:2908,2914 verify convergence and the parallelogram identity. This does not manufacture a dense cyclic subgroup for each A.
* **ZilberPink.** W for the conjectural identifications (Statements.lean:2935–3139). D/Shimura/Pure.lean:30,68,76,93 defines a Lie-lattice datum, finite relative index and zero sets of bounded automorphic forms. Mixed.lean:84,157,167,201,215,219 uses a distinct saturation and special-set predicate. D/Shimura/OptimalSubvariety.lean:23,28,33,44,49,56 has potentially dangerous natural-number suprema and infima. F `shimura_subvarieties`, `shimura_congruence_subgroup`, `mixed_shimura_subvarieties` (Statements.lean:3144,3155,3164) give actual closure and chain tests, with mixed dimension reduced by rank of u. `exists_modularCurve_datum` (:3587) identifies special orbits by a rational quadratic equation and `exists_mixedShimura_torus` (:3604) identifies special sets by exponentials of rational translates. `exists_mixedShimura_ellipticFamily` (:3624) constructs a datum. None alone transports arbitrary classical equations and all dimensions on products of j-lines.
* **Sanity and Extras.** The 46 Sanity checks (Statements.lean:3187–3665) are separate literal tests of constructions and conditional identities. Their F labels refer to those tests, including the explicit nonexamples, not general equivalence certificates. The five extra axiom probes (Check.lean:1698,1702,1706,1710,1714) are W for transfer, see N/Extras/ArithmeticQuotients.lean:70,107,123 and N/Extras/MumfordTate.lean:501,537. The former needs specific tower or basepoint data and the latter has projection and representation restrictions.

### Declaration ledger

Each row identifies the exact public name, proposition, implementation and guarded wrapper. The tier applies to the literal result in the scope described above. The final column identifies definition sites for inspection, using D/ relative paths. These are lexical aids curated for namespace collisions, not a transitive elaborator trace. The family notes take precedence for overloaded names. P rows use Mathlib in the proposition even when the implementation imports project definitions.

<details><summary>Abc · 4 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.abc` | **P** | Statements.lean:68 | T/Abc.lean:18 | Check.lean:15 | —
`Theorems.abc_explicit` | **P** | Statements.lean:76 | T/Abc.lean:31 | Check.lean:20 | —
`Theorems.abc_finite` | **P** | Statements.lean:83 | T/Abc.lean:38 | Check.lean:25 | —
`Theorems.abc_int` | **P** | Statements.lean:90 | T/Abc.lean:66 | Check.lean:30 | —

</details>

<details><summary>AbcNumberField · 7 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.abc_numberField` | **P** | Statements.lean:112 | T/AbcNumberField.lean:29 | Check.lean:35 | —
`Theorems.abc_numberField_of_finrank_le` | **P** | Statements.lean:123 | T/AbcNumberField.lean:43 | Check.lean:40 | —
`Theorems.abc_numberField_explicit` | **F** | Statements.lean:136 | T/AbcNumberField.lean:60 | Check.lean:46 | logRadical NumberField/Radical.lean:36
`Theorems.abc_numberField_relative` | **F** | Statements.lean:148 | T/AbcNumberField.lean:72 | Check.lean:52 | logRadical NumberField/Radical.lean:36
`Theorems.abc_numberField_all_degrees` | **F** | Statements.lean:160 | T/AbcNumberField.lean:84 | Check.lean:58 | logRadical NumberField/Radical.lean:36
`Theorems.abc_numberField_all_degrees_two` | **F** | Statements.lean:171 | T/AbcNumberField.lean:95 | Check.lean:64 | logRadical NumberField/Radical.lean:36
`Theorems.unit_equation_finite` | **P** | Statements.lean:179 | T/AbcNumberField.lean:103 | Check.lean:70 | —

</details>

<details><summary>AbcManyTerms · 3 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.abc_many_terms` | **P** | Statements.lean:200 | T/AbcManyTerms.lean:27 | Check.lean:76 | —
`Theorems.abc_many_terms_numberField` | **F** | Statements.lean:210 | T/AbcManyTerms.lean:65 | Check.lean:81 | truncatedCount NumberField/Radical.lean:27
`Theorems.abc_many_terms_explicit` | **F** | Statements.lean:226 | T/AbcManyTerms.lean:82 | Check.lean:87 | truncatedCount NumberField/Radical.lean:27

</details>

<details><summary>Fermat · 5 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.eventually_fermatLastTheoremFor` | **P** | Statements.lean:247 | T/Fermat.lean:19 | Check.lean:93 | —
`Theorems.fermatLastTheoremFor_of_lt` | **P** | Statements.lean:253 | T/Fermat.lean:25 | Check.lean:99 | —
`Theorems.fermat_catalan` | **P** | Statements.lean:261 | T/Fermat.lean:32 | Check.lean:105 | —
`Theorems.generalized_fermat` | **P** | Statements.lean:271 | T/Fermat.lean:49 | Check.lean:110 | —
`Theorems.beal_finite` | **P** | Statements.lean:281 | T/Fermat.lean:59 | Check.lean:116 | —

</details>

<details><summary>PerfectPowers · 5 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.pillai` | **P** | Statements.lean:297 | T/PerfectPowers.lean:22 | Check.lean:121 | —
`Theorems.pillai_perfect_powers` | **P** | Statements.lean:306 | T/PerfectPowers.lean:45 | Check.lean:126 | —
`Theorems.hall` | **P** | Statements.lean:314 | T/PerfectPowers.lean:61 | Check.lean:132 | —
`Theorems.mordell_equation_finite` | **P** | Statements.lean:321 | T/PerfectPowers.lean:91 | Check.lean:137 | —
`Theorems.mahler_waring` | **P** | Statements.lean:330 | T/PerfectPowers.lean:107 | Check.lean:143 | —

</details>

<details><summary>PrimeFactors · 5 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.infinite_non_wieferich` | **P** | Statements.lean:346 | T/PrimeFactors.lean:20 | Check.lean:148 | —
`Theorems.powerful_triples_finite` | **P** | Statements.lean:353 | T/PrimeFactors.lean:53 | Check.lean:154 | —
`Theorems.erdos_woods` | **P** | Statements.lean:359 | T/PrimeFactors.lean:73 | Check.lean:160 | —
`Theorems.erdos_woods_finite` | **P** | Statements.lean:365 | T/PrimeFactors.lean:93 | Check.lean:165 | —
`Theorems.brocard_finite` | **P** | Statements.lean:372 | T/PrimeFactors.lean:101 | Check.lean:171 | —

</details>

<details><summary>FourTerm · 3 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.fermat_surface_finite` | **P** | Statements.lean:389 | T/FourTerm.lean:30 | Check.lean:176 | —
`Theorems.fermat_surface_effective` | **F** | Statements.lean:400 | T/FourTerm.lean:49 | Check.lean:182 | truncatedCount NumberField/Radical.lean:27
`Theorems.four_term_height_le` | **F** | Statements.lean:417 | T/FourTerm.lean:70 | Check.lean:188 | truncatedCount NumberField/Radical.lean:27

</details>

<details><summary>SumProduct · 4 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.erdos_szemeredi` | **P** | Statements.lean:438 | T/SumProduct.lean:24 | Check.lean:194 | —
`Theorems.erdos_szemeredi_iterated` | **P** | Statements.lean:446 | T/SumProduct.lean:33 | Check.lean:199 | —
`Theorems.erdos_szemeredi_explicit` | **F** | Statements.lean:456 | T/SumProduct.lean:43 | Check.lean:205 | tower Size/Tower.lean:14
`Theorems.erdos_szemeredi_three_sets` | **F** | Statements.lean:468 | T/SumProduct.lean:56 | Check.lean:211 | tower Size/Tower.lean:14

</details>

<details><summary>Szpiro · 11 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.szpiro` | **F** | Statements.lean:491 | T/Szpiro.lean:32 | Check.lean:217 | tameConductor EllipticCurve/Invariants.lean:57
`Theorems.szpiro_explicit` | **F** | Statements.lean:501 | T/Szpiro.lean:51 | Check.lean:222 | tameConductor EllipticCurve/Invariants.lean:57
`Theorems.szpiro_semistable` | **P** | Statements.lean:510 | T/Szpiro.lean:60 | Check.lean:227 | —
`Theorems.szpiro_faltingsHeight` | **W** | Statements.lean:518 | T/Szpiro.lean:90 | Check.lean:233 | faltingsHeight AbelianVariety/FaltingsHeight.lean:131 · faltingsHeight EllipticCurve/Invariants.lean:74 · tameConductor EllipticCurve/Invariants.lean:57
`Theorems.szpiro_faltingsHeight_explicit` | **W** | Statements.lean:526 | T/Szpiro.lean:102 | Check.lean:239 | faltingsHeight AbelianVariety/FaltingsHeight.lean:131 · faltingsHeight EllipticCurve/Invariants.lean:74 · tameConductor EllipticCurve/Invariants.lean:57
`Theorems.szpiro_tamagawaProduct` | **W** | Statements.lean:535 | T/Szpiro.lean:111 | Check.lean:245 | tamagawaProduct EllipticCurve/Invariants.lean:96 · tameConductor EllipticCurve/Invariants.lean:57
`Theorems.szpiro_tamagawaProduct_explicit` | **W** | Statements.lean:544 | T/Szpiro.lean:132 | Check.lean:251 | tamagawaProduct EllipticCurve/Invariants.lean:96 · tameConductor EllipticCurve/Invariants.lean:57
`Theorems.exists_globallyMinimal` | **P** | Statements.lean:552 | T/Szpiro.lean:143 | Check.lean:257 | —
`Theorems.szpiro_numberField` | **F** | Statements.lean:560 | T/Szpiro.lean:153 | Check.lean:263 | minimalDiscriminant EllipticCurve/Invariants.lean:38 · tameConductor EllipticCurve/Invariants.lean:57
`Theorems.szpiro_numberField_explicit` | **F** | Statements.lean:572 | T/Szpiro.lean:179 | Check.lean:269 | minimalDiscriminant EllipticCurve/Invariants.lean:38 · tameConductor EllipticCurve/Invariants.lean:57
`Theorems.szpiro_height_j` | **F** | Statements.lean:581 | T/Szpiro.lean:189 | Check.lean:275 | tameConductor EllipticCurve/Invariants.lean:57

</details>

<details><summary>Riemann · 5 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.riemannHypothesis` | **P** | Statements.lean:600 | T/Riemann.lean:21 | Check.lean:280 | —
`Theorems.generalizedRiemannHypothesis` | **P** | Statements.lean:606 | T/Riemann.lean:32 | Check.lean:286 | —
`Theorems.extendedRiemannHypothesis` | **P** | Statements.lean:614 | T/Riemann.lean:39 | Check.lean:292 | —
`Theorems.extendedRiemannHypothesis_entire` | **P** | Statements.lean:627 | T/Riemann.lean:57 | Check.lean:298 | —
`Theorems.exists_continuation_dedekindZeta` | **P** | Statements.lean:634 | T/Riemann.lean:65 | Check.lean:304 | —

</details>

<details><summary>Artin · 5 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.artin_holomorphy` | **F** | Statements.lean:653 | T/Artin.lean:26 | Check.lean:310 | IsArtinEulerFactor NumberField/ArtinLFunction.lean:33
`Theorems.artin_holomorphy_riemannHypothesis` | **F** | Statements.lean:667 | T/Artin.lean:49 | Check.lean:316 | IsArtinEulerFactor NumberField/ArtinLFunction.lean:33
`Theorems.exists_isArtinEulerFactor` | **F** | Statements.lean:678 | T/Artin.lean:63 | Check.lean:322 | IsArtinEulerFactor NumberField/ArtinLFunction.lean:33
`Theorems.dedekind_conjecture` | **P** | Statements.lean:687 | T/Artin.lean:72 | Check.lean:328 | —
`Theorems.brauer_conjecture` | **P** | Statements.lean:698 | T/Artin.lean:84 | Check.lean:334 | —

</details>

<details><summary>NumberFields · 10 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.classGroup_torsion_le` | **P** | Statements.lean:718 | T/NumberFields.lean:29 | Check.lean:340 | —
`Theorems.classGroup_torsion_le_explicit` | **F** | Statements.lean:725 | T/NumberFields.lean:37 | Check.lean:346 | tower Size/Tower.lean:14
`Theorems.card_numberFields_discr_le` | **F** | Statements.lean:733 | T/NumberFields.lean:52 | Check.lean:352 | NumberSubfield NumberField/Subfield.lean:14
`Theorems.card_numberFields_discr_le_explicit` | **F** | Statements.lean:739 | T/NumberFields.lean:59 | Check.lean:358 | NumberSubfield NumberField/Subfield.lean:14 · tower Size/Tower.lean:14
`Theorems.malle_upper_bound` | **F** | Statements.lean:751 | T/NumberFields.lean:71 | Check.lean:364 | NumberSubfield NumberField/Subfield.lean:14 · index NumberField/Subfield.lean:28
`Theorems.malle_upper_bound_explicit` | **F** | Statements.lean:758 | T/NumberFields.lean:79 | Check.lean:370 | NumberSubfield NumberField/Subfield.lean:14 · index NumberField/Subfield.lean:28 · tower Size/Tower.lean:14
`Theorems.card_numberFields_discr_eq` | **F** | Statements.lean:766 | T/NumberFields.lean:90 | Check.lean:376 | NumberSubfield NumberField/Subfield.lean:14
`Theorems.card_numberFields_discr_eq_explicit` | **F** | Statements.lean:772 | T/NumberFields.lean:97 | Check.lean:382 | NumberSubfield NumberField/Subfield.lean:14 · tower Size/Tower.lean:14
`Theorems.card_numberFields_unramified_outside` | **F** | Statements.lean:780 | T/NumberFields.lean:105 | Check.lean:388 | NumberSubfield NumberField/Subfield.lean:14
`Theorems.card_numberFields_unramified_outside_explicit` | **F** | Statements.lean:787 | T/NumberFields.lean:113 | Check.lean:394 | NumberSubfield NumberField/Subfield.lean:14 · tower Size/Tower.lean:14

</details>

<details><summary>Roth · 6 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.roth` | **P** | Statements.lean:805 | T/Roth.lean:20 | Check.lean:400 | —
`Theorems.roth_lower_bound` | **P** | Statements.lean:812 | T/Roth.lean:38 | Check.lean:405 | —
`Theorems.not_liouvilleWith_of_isAlgebraic` | **P** | Statements.lean:819 | T/Roth.lean:54 | Check.lean:411 | —
`Theorems.roth_effective` | **P** | Statements.lean:830 | T/Roth.lean:81 | Check.lean:417 | —
`Theorems.ridout` | **P** | Statements.lean:845 | T/Roth.lean:98 | Check.lean:422 | —
`Theorems.ridout_effective` | **P** | Statements.lean:856 | T/Roth.lean:138 | Check.lean:427 | —

</details>

<details><summary>Thue · 1 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.thue` | **P** | Statements.lean:880 | T/Thue.lean:20 | Check.lean:433 | —

</details>

<details><summary>Subspace · 3 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.schmidt_subspace` | **P** | Statements.lean:899 | T/Subspace.lean:27 | Check.lean:438 | —
`Theorems.schmidt_subspace_numberField` | **P** | Statements.lean:913 | T/Subspace.lean:76 | Check.lean:444 | —
`Theorems.schmidt_subspace_effective` | **P** | Statements.lean:936 | T/Subspace.lean:102 | Check.lean:450 | —

</details>

<details><summary>Skolem · 5 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.skolem_decidable` | **P** | Statements.lean:971 | T/Skolem.lean:24 | Check.lean:456 | —
`Theorems.skolem_explicit` | **F** | Statements.lean:979 | T/Skolem.lean:42 | Check.lean:462 | tower Size/Tower.lean:14
`Theorems.skolem_mahler_lech` | **P** | Statements.lean:990 | T/Skolem.lean:57 | Check.lean:467 | —
`Theorems.skolem_mahler_lech_explicit` | **F** | Statements.lean:997 | T/Skolem.lean:67 | Check.lean:473 | tower Size/Tower.lean:14
`Theorems.skolem_mahler_lech_computable` | **F** | Statements.lean:1008 | T/Skolem.lean:80 | Check.lean:479 | toLists Recurrence.lean:24

</details>

<details><summary>Positivity · 15 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.positivity_decidable_of_separable` | **F** | Statements.lean:1027 | T/Positivity.lean:27 | Check.lean:485 | toLists Recurrence.lean:24
`Theorems.positivity_explicit_of_separable` | **F** | Statements.lean:1036 | T/Positivity.lean:39 | Check.lean:491 | tower Size/Tower.lean:14
`Theorems.ultimate_positivity_decidable_of_separable` | **F** | Statements.lean:1047 | T/Positivity.lean:52 | Check.lean:497 | toLists Recurrence.lean:24
`Theorems.ultimate_positivity_explicit_of_separable` | **F** | Statements.lean:1057 | T/Positivity.lean:65 | Check.lean:503 | tower Size/Tower.lean:14
`Theorems.positivity_decidable_of_order_le_five` | **F** | Statements.lean:1067 | T/Positivity.lean:78 | Check.lean:509 | toLists Recurrence.lean:24
`Theorems.positivity_decidable_of_hasTameClasses` | **W** | Statements.lean:1079 | T/Positivity.lean:95 | Check.lean:515 | HasTameClasses Recurrence.lean:108 · toLists Recurrence.lean:24
`Theorems.positivity_explicit_of_hasTameClasses` | **W** | Statements.lean:1090 | T/Positivity.lean:107 | Check.lean:521 | HasTameClasses Recurrence.lean:108 · tower Size/Tower.lean:14
`Theorems.positivity_decidable_of_simple_dominant` | **W** | Statements.lean:1102 | T/Positivity.lean:121 | Check.lean:527 | IsClassForm Recurrence.lean:38 · IsNondegenerate Recurrence.lean:44 · dominantDegree Recurrence.lean:63
`Theorems.sign_eq_sign_dominantPart` | **W** | Statements.lean:1115 | T/Positivity.lean:140 | Check.lean:533 | IsClassForm Recurrence.lean:38 · IsNondegenerate Recurrence.lean:44 · dominantPart Recurrence.lean:58
`Theorems.sign_dichotomy_of_isTameClass` | **W** | Statements.lean:1129 | T/Positivity.lean:155 | Check.lean:539 | IsClassForm Recurrence.lean:38 · IsNondegenerate Recurrence.lean:44 · IsTameClass Recurrence.lean:102
`Theorems.exists_classForm` | **F** | Statements.lean:1142 | T/Positivity.lean:171 | Check.lean:545 | IsClassForm Recurrence.lean:38
`Theorems.classForm_isNondegenerate` | **F** | Statements.lean:1149 | T/Positivity.lean:178 | Check.lean:551 | IsClassForm Recurrence.lean:38 · IsNondegenerate Recurrence.lean:44
`Theorems.classForm_sum_natDegree_le` | **F** | Statements.lean:1157 | T/Positivity.lean:186 | Check.lean:557 | IsClassForm Recurrence.lean:38
`Theorems.classForm_dominantDegree_eq_zero` | **F** | Statements.lean:1164 | T/Positivity.lean:192 | Check.lean:563 | IsClassForm Recurrence.lean:38 · dominantDegree Recurrence.lean:63
`Theorems.isTameClass_of_dominantDegree_eq_zero` | **W** | Statements.lean:1172 | T/Positivity.lean:199 | Check.lean:569 | IsTameClass Recurrence.lean:102 · dominantDegree Recurrence.lean:63

</details>

<details><summary>PolynomialMaps · 10 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.fueter_polya_conjecture` | **P** | Statements.lean:1190 | T/PolynomialMaps.lean:27 | Check.lean:575 | —
`Theorems.bijOn_cantor_pairing` | **P** | Statements.lean:1199 | T/PolynomialMaps.lean:49 | Check.lean:581 | —
`Theorems.totalDegree_eq_two_of_bijOn_sector` | **P** | Statements.lean:1207 | T/PolynomialMaps.lean:77 | Check.lean:587 | —
`Theorems.not_irrational_of_bijOn_sector` | **P** | Statements.lean:1219 | T/PolynomialMaps.lean:90 | Check.lean:593 | —
`Theorems.range_eval_int_ne_range_nat` | **P** | Statements.lean:1226 | T/PolynomialMaps.lean:101 | Check.lean:599 | —
`Theorems.encard_range_eval_int_le_of_bddBelow` | **P** | Statements.lean:1234 | T/PolynomialMaps.lean:112 | Check.lean:605 | —
`Theorems.not_bijOn_eval_int` | **P** | Statements.lean:1242 | T/PolynomialMaps.lean:124 | Check.lean:611 | —
`Theorems.not_bijective_eval_rat` | **P** | Statements.lean:1249 | T/PolynomialMaps.lean:133 | Check.lean:617 | —
`Theorems.exists_injective_eval_rat` | **P** | Statements.lean:1255 | T/PolynomialMaps.lean:139 | Check.lean:623 | —
`Theorems.injective_pow_add_three_mul_pow` | **P** | Statements.lean:1261 | T/PolynomialMaps.lean:151 | Check.lean:629 | —

</details>

<details><summary>Mordell · 13 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.mordell` | **F** | Statements.lean:1277 | T/Mordell.lean:29 | Check.lean:635 | SmoothCurve Curve/Basic.lean:29 · genus Curve/Basic.lean:62
`Theorems.mordell_uniform` | **F** | Statements.lean:1285 | T/Mordell.lean:37 | Check.lean:640 | SmoothCurve Curve/Basic.lean:29 · genus Curve/Basic.lean:62
`Theorems.mordell_uniform_explicit` | **F** | Statements.lean:1292 | T/Mordell.lean:46 | Check.lean:645 | SmoothCurve Curve/Basic.lean:29 · genus Curve/Basic.lean:62
`Theorems.mordell_uniform_strong` | **F** | Statements.lean:1302 | T/Mordell.lean:55 | Check.lean:651 | SmoothCurve Curve/Basic.lean:29 · genus Curve/Basic.lean:62
`Theorems.mordell_uniform_strong_effective` | **F** | Statements.lean:1312 | T/Mordell.lean:71 | Check.lean:657 | IsPlaneModel Curve/PlaneModel.lean:31 · SmoothCurve Curve/Basic.lean:29 · genus Curve/Basic.lean:62
`Theorems.mordell_affine_plane_curve` | **F** | Statements.lean:1325 | T/Mordell.lean:86 | Check.lean:663 | IsPlaneModel Curve/PlaneModel.lean:31 · SmoothCurve Curve/Basic.lean:29 · genus Curve/Basic.lean:62
`Theorems.mordell_effective` | **F** | Statements.lean:1340 | T/Mordell.lean:103 | Check.lean:669 | IsPlaneModel Curve/PlaneModel.lean:31 · SmoothCurve Curve/Basic.lean:29 · genus Curve/Basic.lean:62
`Theorems.mordell_plane_curve` | **P** | Statements.lean:1354 | T/Mordell.lean:117 | Check.lean:675 | —
`Theorems.mordell_plane_curve_effective` | **P** | Statements.lean:1366 | T/Mordell.lean:135 | Check.lean:681 | —
`Theorems.mordell_superelliptic` | **P** | Statements.lean:1381 | T/Mordell.lean:152 | Check.lean:687 | —
`Theorems.mordell_superelliptic_effective` | **P** | Statements.lean:1391 | T/Mordell.lean:169 | Check.lean:693 | —
`Theorems.mordell_hyperelliptic` | **P** | Statements.lean:1404 | T/Mordell.lean:184 | Check.lean:699 | —
`Theorems.fermat_curve_finite` | **P** | Statements.lean:1412 | T/Mordell.lean:192 | Check.lean:705 | —

</details>

<details><summary>SharpMordell · 12 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.sharp_mordell` | **F** | Statements.lean:1439 | T/SharpMordell.lean:33 | Check.lean:711 | IsHeight Curve/Family.lean:175 · Pair Curve/Pair.lean:36 · WeilFamily Curve/Family.lean:151
`Theorems.sharp_mordell_families` | **F** | Statements.lean:1450 | T/SharpMordell.lean:50 | Check.lean:716 | IsHeight Curve/Family.lean:175 · Pair Curve/Pair.lean:36 · WeilFamily Curve/Family.lean:151
`Theorems.sharp_mordell_explicit_family` | **W** | Statements.lean:1458 | T/SharpMordell.lean:58 | Check.lean:722 | IsHeight Curve/Family.lean:175 · Pair Curve/Pair.lean:36 · WeilFamily Curve/Family.lean:151
`Theorems.sharp_mordell_explicit` | **F** | Statements.lean:1468 | T/SharpMordell.lean:68 | Check.lean:728 | Pair Curve/Pair.lean:36 · conductor Curve/Pair.lean:77 · discHeight Curve/DiscHeight.lean:129
`Theorems.sharp_mordell_discs` | **W** | Statements.lean:1479 | T/SharpMordell.lean:79 | Check.lean:734 | DiscLe Curve/DiscHeight.lean:119 · Pair Curve/Pair.lean:36 · conductor Curve/Pair.lean:77
`Theorems.sharp_mordell_pluricanonical` | **W** | Statements.lean:1496 | T/SharpMordell.lean:96 | Check.lean:740 | IsBaseChange Curve/Basic.lean:72 · IsLogarithmic Curve/FormValue.lean:30 · IsParameter Curve/FormValue.lean:39
`Theorems.discHeight_sub_weilHeight_bounded` | **F** | Statements.lean:1517 | T/SharpMordell.lean:119 | Check.lean:746 | IsHeight Curve/Family.lean:175 · Pair Curve/Pair.lean:36 · WeilFamily Curve/Family.lean:151
`Theorems.isGLB_discHeight` | **F** | Statements.lean:1523 | T/SharpMordell.lean:125 | Check.lean:752 | DiscLe Curve/DiscHeight.lean:119 · Pair Curve/Pair.lean:36 · discHeight Curve/DiscHeight.lean:129
`Theorems.exists_coordinate_and_expansion` | **F** | Statements.lean:1530 | T/SharpMordell.lean:131 | Check.lean:758 | IsExpansion Curve/DiscHeight.lean:90 · IsIdeal Curve/DiscHeight.lean:101 · IsPolynomial Curve/DiscHeight.lean:106
`Theorems.exists_rational_points_above_divisor` | **F** | Statements.lean:1537 | T/SharpMordell.lean:140 | Check.lean:764 | IsBaseChange Curve/Basic.lean:72 · Pair Curve/Pair.lean:36 · SmoothCurve Curve/Basic.lean:29
`Theorems.finite_bad_primes` | **F** | Statements.lean:1546 | T/SharpMordell.lean:152 | Check.lean:770 | Pair Curve/Pair.lean:36 · bad Curve/Pair.lean:69
`Theorems.isGoodAt_iff_hasGoodReduction` | **F** | Statements.lean:1552 | T/SharpMordell.lean:157 | Check.lean:776 | HasGoodReduction Curve/Basic.lean:78 · IsGoodAt Curve/Pair.lean:61 · Pair Curve/Pair.lean:36

</details>

<details><summary>Siegel · 5 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.siegel` | **F** | Statements.lean:1576 | T/Siegel.lean:32 | Check.lean:782 | IsPlaneModel Curve/PlaneModel.lean:31 · SmoothCurve Curve/Basic.lean:29 · genus Curve/Basic.lean:62
`Theorems.siegel_effective` | **F** | Statements.lean:1592 | T/Siegel.lean:51 | Check.lean:787 | IsPlaneModel Curve/PlaneModel.lean:31 · SmoothCurve Curve/Basic.lean:29 · genus Curve/Basic.lean:62
`Theorems.siegel_hyperelliptic` | **P** | Statements.lean:1609 | T/Siegel.lean:70 | Check.lean:793 | —
`Theorems.siegel_elliptic` | **P** | Statements.lean:1618 | T/Siegel.lean:95 | Check.lean:799 | —
`Theorems.siegel_elliptic_int` | **P** | Statements.lean:1625 | T/Siegel.lean:123 | Check.lean:804 | —

</details>

<details><summary>Shafarevich · 3 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.shafarevich` | **F** | Statements.lean:1643 | T/Shafarevich.lean:28 | Check.lean:810 | IsGoodOutside Curve/Basic.lean:84 · SmoothCurve Curve/Basic.lean:29 · genus Curve/Basic.lean:62
`Theorems.shafarevich_effective` | **F** | Statements.lean:1656 | T/Shafarevich.lean:48 | Check.lean:815 | IsGoodOutside Curve/Basic.lean:84 · IsPlaneModel Curve/PlaneModel.lean:31 · SmoothCurve Curve/Basic.lean:29
`Theorems.shafarevich_elliptic` | **P** | Statements.lean:1669 | T/Shafarevich.lean:61 | Check.lean:821 | —

</details>

<details><summary>BogomolovMiyaokaYau · 5 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.bogomolov_miyaoka_yau` | **W** | Statements.lean:1697 | T/BogomolovMiyaokaYau.lean:39 | Check.lean:827 | IsBaseChange Curve/Basic.lean:72 · IsGoodOutside Curve/Basic.lean:84 · IsStable Curve/Nodal.lean:97
`Theorems.canonical_class_inequality` | **W** | Statements.lean:1714 | T/BogomolovMiyaokaYau.lean:79 | Check.lean:833 | IsBaseChange Curve/Basic.lean:72 · IsGoodOutside Curve/Basic.lean:84 · IsStable Curve/Nodal.lean:97
`Theorems.bogomolov_miyaoka_yau_explicit` | **W** | Statements.lean:1731 | T/BogomolovMiyaokaYau.lean:98 | Check.lean:839 | IsBaseChange Curve/Basic.lean:72 · IsStable Curve/Nodal.lean:97 · SmoothCurve Curve/Basic.lean:29
`Theorems.szpiro_higher_genus` | **W** | Statements.lean:1746 | T/BogomolovMiyaokaYau.lean:113 | Check.lean:845 | IsBaseChange Curve/Basic.lean:72 · IsGoodOutside Curve/Basic.lean:84 · IsStable Curve/Nodal.lean:97
`Theorems.szpiro_higher_genus_explicit` | **W** | Statements.lean:1760 | T/BogomolovMiyaokaYau.lean:134 | Check.lean:851 | IsBaseChange Curve/Basic.lean:72 · IsStable Curve/Nodal.lean:97 · SmoothCurve Curve/Basic.lean:29

</details>

<details><summary>Vojta · 4 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.vojta` | **F** | Statements.lean:1786 | T/Vojta.lean:32 | Check.lean:857 | Divisor Variety/SmoothProper.lean:104 · IsBig Variety/SmoothProper.lean:126 · IsCanonical Variety/SmoothProper.lean:136
`Theorems.vojta_truncated` | **F** | Statements.lean:1801 | T/Vojta.lean:56 | Check.lean:862 | Divisor Variety/SmoothProper.lean:104 · IsBig Variety/SmoothProper.lean:126 · IsCanonical Variety/SmoothProper.lean:136
`Theorems.vojta_all_degrees` | **F** | Statements.lean:1817 | T/Vojta.lean:78 | Check.lean:867 | Divisor Variety/SmoothProper.lean:104 · IsBig Variety/SmoothProper.lean:126 · IsCanonical Variety/SmoothProper.lean:136
`Theorems.vojta_explicit` | **W** | Statements.lean:1843 | T/Vojta.lean:109 | Check.lean:873 | Divisor Variety/SmoothProper.lean:104 · HasModulus Variety/Presentation.lean:73 · IsNormalCrossings Variety/SmoothProper.lean:141

</details>

<details><summary>BombieriLang · 5 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.bombieri_lang` | **F** | Statements.lean:1877 | T/BombieriLang.lean:29 | Check.lean:878 | IsGeneralType Variety/GeneralType.lean:73 · IsPoint Variety/Projective.lean:59 · ProjVariety Variety/Projective.lean:25
`Theorems.bombieri_lang_strong` | **F** | Statements.lean:1889 | T/BombieriLang.lean:51 | Check.lean:883 | IsGeneralType Variety/GeneralType.lean:73 · IsPoint Variety/Projective.lean:59 · ProjVariety Variety/Projective.lean:25
`Theorems.bombieri_lang_effective` | **W** | Statements.lean:1905 | T/BombieriLang.lean:67 | Check.lean:889 | HasRelationOfSize Size/Polynomial.lean:32 · IsAlgebraicOfSize Size/Polynomial.lean:38 · IsGeneralType Variety/GeneralType.lean:73
`Theorems.bombieri_lang_explicit` | **W** | Statements.lean:1920 | T/BombieriLang.lean:82 | Check.lean:895 | IsAlgebraicOfSize Size/Polynomial.lean:38 · IsGeneralType Variety/GeneralType.lean:73 · IsPoint Variety/Projective.lean:59
`Theorems.exists_chart_size` | **F** | Statements.lean:1935 | T/BombieriLang.lean:97 | Check.lean:901 | IsAlgebraicOfSize Size/Polynomial.lean:38 · ProjVariety Variety/Projective.lean:25 · affineCoord Variety/Projective.lean:68

</details>

<details><summary>UniformBombieriLang · 4 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.bombieri_lang_uniform` | **F** | Statements.lean:1959 | T/UniformBombieriLang.lean:30 | Check.lean:907 | DominatesGeneralType Variety/Affine.lean:35 · IsCutOutInDegree Variety/Affine.lean:27
`Theorems.bombieri_lang_uniform_explicit` | **F** | Statements.lean:1971 | T/UniformBombieriLang.lean:51 | Check.lean:913 | DominatesGeneralType Variety/Affine.lean:35 · IsCutOutInDegree Variety/Affine.lean:27
`Theorems.bombieri_lang_uniform_cover` | **F** | Statements.lean:1984 | T/UniformBombieriLang.lean:68 | Check.lean:919 | DominatesGeneralType Variety/Affine.lean:35 · IsCutOutInDegree Variety/Affine.lean:27
`Theorems.bombieri_lang_uniform_count` | **W** | Statements.lean:2000 | T/UniformBombieriLang.lean:86 | Check.lean:925 | IsGeneralType Variety/GeneralType.lean:73 · IsCutOutInDegree Variety/Affine.lean:27

</details>

<details><summary>LangVojta · 11 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.lang_vojta` | **F** | Statements.lean:2025 | T/LangVojta.lean:40 | Check.lean:931 | IsLogGeneralType Variety/LogGeneralType.lean:41 · IsProjectiveSpecialization Variety/GenericPoint.lean:34 · commonZeroValuations Variety/GenericPoint.lean:43
`Theorems.lang_vojta_strong` | **F** | Statements.lean:2045 | T/LangVojta.lean:61 | Check.lean:936 | IsLogGeneralType Variety/LogGeneralType.lean:41 · IsProjectiveSpecialization Variety/GenericPoint.lean:34 · commonZeroValuations Variety/GenericPoint.lean:43
`Theorems.lang_vojta_effective` | **W** | Statements.lean:2068 | T/LangVojta.lean:85 | Check.lean:942 | AlgebraicPolySizeLE Size/Variety.lean:26 · HasRelationOfSize Size/Polynomial.lean:32 · IsGenericPointOfSize Size/Variety.lean:38
`Theorems.lang_vojta_special_set` | **W** | Statements.lean:2089 | T/LangVojta.lean:107 | Check.lean:948 | AlgebraicPolySizeLE Size/Variety.lean:26 · IsGenericPointOfSize Size/Variety.lean:38 · IsLogGeneralType Variety/LogGeneralType.lean:41
`Theorems.lang_special_set` | **W** | Statements.lean:2109 | T/LangVojta.lean:128 | Check.lean:954 | AlgebraicPolySizeLE Size/Variety.lean:26 · IsGeneralType Variety/GeneralType.lean:73 · IsGenericPointOfSize Size/Variety.lean:38
`Theorems.kobayashi_lang` | **W** | Statements.lean:2126 | T/LangVojta.lean:150 | Check.lean:960 | IsBrodyHyperbolic Variety/Hyperbolic.lean:23 · IsGeneralType Variety/GeneralType.lean:73 · IsProjectiveSpecialization Variety/GenericPoint.lean:34
`Theorems.kobayashi_lang_logarithmic` | **W** | Statements.lean:2138 | T/LangVojta.lean:169 | Check.lean:965 | IsHyperbolicModulo Variety/Hyperbolic.lean:44 · IsLogGeneralType Variety/LogGeneralType.lean:41 · IsProjectiveSpecialization Variety/GenericPoint.lean:34
`Theorems.lang_hyperbolic` | **W** | Statements.lean:2153 | T/LangVojta.lean:186 | Check.lean:971 | IsBrodyHyperbolic Variety/Hyperbolic.lean:23
`Theorems.lang_hyperbolic_effective` | **W** | Statements.lean:2164 | T/LangVojta.lean:197 | Check.lean:976 | AlgebraicPolySizeLE Size/Variety.lean:26 · IsBrodyHyperbolic Variety/Hyperbolic.lean:23
`Theorems.lang_vojta_hyperbolic_effective` | **W** | Statements.lean:2178 | T/LangVojta.lean:213 | Check.lean:982 | AlgebraicPolySizeLE Size/Variety.lean:26 · IsHyperbolicModulo Variety/Hyperbolic.lean:44 · boundaryPrimeSum Variety/GenericPoint.lean:55
`Theorems.lang_hyperbolic_computable` | **W** | Statements.lean:2201 | T/LangVojta.lean:238 | Check.lean:988 | IsHyperbolicModulo Variety/Hyperbolic.lean:44 · PolynomialCode Size/PolynomialCode.lean:15

</details>

<details><summary>ShafarevichVarieties · 10 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.shafarevich_hypersurfaces` | **W** | Statements.lean:2227 | T/ShafarevichVarieties.lean:33 | Check.lean:994 | HasGoodReduction Variety/Hypersurface.lean:37
`Theorems.shafarevich_hypersurfaces_count` | **W** | Statements.lean:2236 | T/ShafarevichVarieties.lean:42 | Check.lean:1000 | HasGoodReduction Variety/Hypersurface.lean:37
`Theorems.shafarevich_hypersurfaces_effective` | **W** | Statements.lean:2249 | T/ShafarevichVarieties.lean:55 | Check.lean:1006 | HasGoodReduction Variety/Hypersurface.lean:37
`Theorems.shafarevich_generalType` | **W** | Statements.lean:2263 | T/ShafarevichVarieties.lean:71 | Check.lean:1012 | Birational Variety/SmoothProjective.lean:103 · HasSmoothReduction Variety/SmoothProjective.lean:87 · IsOfGeneralType Variety/SmoothProjective.lean:149
`Theorems.shafarevich_generalType_count` | **W** | Statements.lean:2272 | T/ShafarevichVarieties.lean:84 | Check.lean:1018 | Birational Variety/SmoothProjective.lean:103 · HasSmoothReduction Variety/SmoothProjective.lean:87 · IsOfGeneralType Variety/SmoothProjective.lean:149
`Theorems.shafarevich_generalType_effective` | **W** | Statements.lean:2287 | T/ShafarevichVarieties.lean:103 | Check.lean:1024 | HasSmoothReduction Variety/SmoothProjective.lean:87 · IsGenericZero Variety/SmoothProjective.lean:96 · IsOfGeneralType Variety/SmoothProjective.lean:149
`Theorems.shafarevich_canonicallyPolarised` | **W** | Statements.lean:2307 | T/ShafarevichVarieties.lean:125 | Check.lean:1030 | HasSmoothReduction Variety/SmoothProjective.lean:87 · IsCanonicallyPolarised Variety/SmoothProjective.lean:163 · IsSmoothVariety Variety/SmoothProjective.lean:73
`Theorems.shafarevich_canonicallyPolarised_count` | **W** | Statements.lean:2317 | T/ShafarevichVarieties.lean:135 | Check.lean:1036 | HasSmoothReduction Variety/SmoothProjective.lean:87 · IsCanonicallyPolarised Variety/SmoothProjective.lean:163 · IsSmoothVariety Variety/SmoothProjective.lean:73
`Theorems.shafarevich_minimalSurfaces` | **W** | Statements.lean:2330 | T/ShafarevichVarieties.lean:148 | Check.lean:1042 | HasSemiampleCanonicalClass Variety/SmoothProjective.lean:156 · HasSmoothReduction Variety/SmoothProjective.lean:87 · IsOfGeneralType Variety/SmoothProjective.lean:149
`Theorems.shafarevich_minimalSurfaces_count` | **W** | Statements.lean:2339 | T/ShafarevichVarieties.lean:157 | Check.lean:1048 | HasSemiampleCanonicalClass Variety/SmoothProjective.lean:156 · HasSmoothReduction Variety/SmoothProjective.lean:87 · IsOfGeneralType Variety/SmoothProjective.lean:149

</details>

<details><summary>Faltings · 9 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.faltings` | **F** | Statements.lean:2365 | T/Faltings.lean:30 | Check.lean:1054 | AbelianVariety AbelianVariety/Basic.lean:32 · RationalPoint AbelianVariety/Basic.lean:68 · pointsIn AbelianVariety/ClosedEmbedding.lean:24
`Theorems.faltings_finite` | **F** | Statements.lean:2374 | T/Faltings.lean:46 | Check.lean:1059 | AbelianVariety AbelianVariety/Basic.lean:32 · pointsIn AbelianVariety/ClosedEmbedding.lean:24
`Theorems.mordell_lang` | **W** | Statements.lean:2387 | T/Faltings.lean:71 | Check.lean:1064 | AbelianVariety AbelianVariety/Basic.lean:32 · pointsIn AbelianVariety/ClosedEmbedding.lean:24
`Theorems.faltings_effective` | **W** | Statements.lean:2403 | T/Faltings.lean:94 | Check.lean:1069 | AbelianVariety AbelianVariety/Basic.lean:32 · ClosedEmbedding AbelianVariety/ClosedEmbedding.lean:34 · CutsOut AbelianVariety/ClosedEmbedding.lean:57
`Theorems.faltings_effective_degree` | **W** | Statements.lean:2420 | T/Faltings.lean:114 | Check.lean:1075 | AbelianVariety AbelianVariety/Basic.lean:32 · ClosedEmbedding AbelianVariety/ClosedEmbedding.lean:34 · CutsOut AbelianVariety/ClosedEmbedding.lean:57
`Theorems.exists_closedEmbedding` | **F** | Statements.lean:2438 | T/Faltings.lean:138 | Check.lean:1081 | AbelianVariety AbelianVariety/Basic.lean:32 · ClosedEmbedding AbelianVariety/ClosedEmbedding.lean:34
`Theorems.exists_equations_and_subtraction_laws` | **F** | Statements.lean:2445 | T/Faltings.lean:145 | Check.lean:1087 | AbelianVariety AbelianVariety/Basic.lean:32 · ClosedEmbedding AbelianVariety/ClosedEmbedding.lean:34 · CutsOut AbelianVariety/ClosedEmbedding.lean:57
`Theorems.exists_hasCoordinates_of_rational` | **F** | Statements.lean:2455 | T/Faltings.lean:159 | Check.lean:1093 | AbelianVariety AbelianVariety/Basic.lean:32 · ClosedEmbedding AbelianVariety/ClosedEmbedding.lean:34 · RationalPoint AbelianVariety/Basic.lean:68
`Theorems.exists_groupWithLogForms_abelianVariety` | **F** | Statements.lean:2466 | T/Faltings.lean:170 | Check.lean:1099 | AbelianVariety AbelianVariety/Basic.lean:32 · ClosedEmbedding AbelianVariety/ClosedEmbedding.lean:34 · GroupWithLogForms AbelianVariety/GroupWithLogForms.lean:48

</details>

<details><summary>GroupsWithLogForms · 4 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.faltings_logForms` | **W** | Statements.lean:2492 | T/GroupsWithLogForms.lean:34 | Check.lean:1105 | GroupWithLogForms AbelianVariety/GroupWithLogForms.lean:48 · HasClosedForms AbelianVariety/GroupWithLogForms.lean:109 · IsSubgroupOfSize AbelianVariety/GroupWithLogForms.lean:137
`Theorems.faltings_logForms_effective` | **W** | Statements.lean:2513 | T/GroupsWithLogForms.lean:57 | Check.lean:1111 | GroupWithLogForms AbelianVariety/GroupWithLogForms.lean:48
`Theorems.faltings_logForms_cosets` | **W** | Statements.lean:2537 | T/GroupsWithLogForms.lean:82 | Check.lean:1117 | GroupWithLogForms AbelianVariety/GroupWithLogForms.lean:48 · HasClosedForms AbelianVariety/GroupWithLogForms.lean:109 · IsSubgroupOfSize AbelianVariety/GroupWithLogForms.lean:137
`Theorems.exists_groupWithLogForms_multiplicative` | **F** | Statements.lean:2561 | T/GroupsWithLogForms.lean:108 | Check.lean:1123 | GroupWithLogForms AbelianVariety/GroupWithLogForms.lean:48 · HasClosedForms AbelianVariety/GroupWithLogForms.lean:109

</details>

<details><summary>Torsion · 5 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.torsion_conjecture` | **P** | Statements.lean:2581 | T/Torsion.lean:23 | Check.lean:1129 | —
`Theorems.torsion_conjecture_explicit` | **F** | Statements.lean:2591 | T/Torsion.lean:43 | Check.lean:1135 | AbelianVariety AbelianVariety/Basic.lean:32
`Theorems.torsion_conjecture_cm` | **W** | Statements.lean:2601 | T/Torsion.lean:53 | Check.lean:1141 | AbelianVariety AbelianVariety/Basic.lean:32 · cmNumbers NumberField/CMNumbers.lean:18
`Theorems.mem_cmNumbers_of_isOfFinOrder` | **F** | Statements.lean:2608 | T/Torsion.lean:60 | Check.lean:1147 | cmNumbers NumberField/CMNumbers.lean:18
`Theorems.mem_cmNumbers_of_isTotallyReal_or_isCMField` | **F** | Statements.lean:2614 | T/Torsion.lean:68 | Check.lean:1153 | cmNumbers NumberField/CMNumbers.lean:18

</details>

<details><summary>SerreUniformity · 3 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.serre_uniformity` | **W** | Statements.lean:2634 | T/SerreUniformity.lean:23 | Check.lean:1159 | GeometricPoint EllipticCurve/GaloisAction.lean:22 · HasComplexMultiplication EllipticCurve/GaloisAction.lean:37
`Theorems.serre_uniformity_explicit` | **W** | Statements.lean:2645 | T/SerreUniformity.lean:39 | Check.lean:1165 | GeometricPoint EllipticCurve/GaloisAction.lean:22 · HasComplexMultiplication EllipticCurve/GaloisAction.lean:37
`Theorems.serre_uniformity_rat` | **W** | Statements.lean:2657 | T/SerreUniformity.lean:51 | Check.lean:1171 | GeometricPoint EllipticCurve/GaloisAction.lean:22 · HasComplexMultiplication EllipticCurve/GaloisAction.lean:37

</details>

<details><summary>FaltingsHeight · 13 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.height_conjecture` | **F** | Statements.lean:2681 | T/FaltingsHeight.lean:28 | Check.lean:1177 | AbelianVariety AbelianVariety/Basic.lean:32 · HasGoodReductionAt AbelianVariety/Basic.lean:169 · stableFaltingsHeight AbelianVariety/FaltingsHeight.lean:137
`Theorems.height_conjecture_semistable` | **W** | Statements.lean:2691 | T/FaltingsHeight.lean:43 | Check.lean:1183 | AbelianVariety AbelianVariety/Basic.lean:32 · HasGoodReductionAt AbelianVariety/Basic.lean:169 · HasSemiabelianReduction AbelianVariety/SemiabelianReduction.lean:70
`Theorems.height_conjecture_explicit` | **F** | Statements.lean:2704 | T/FaltingsHeight.lean:59 | Check.lean:1189 | AbelianVariety AbelianVariety/Basic.lean:32 · HasGoodReductionAt AbelianVariety/Basic.lean:169 · faltingsHeightOver AbelianVariety/FaltingsHeight.lean:124
`Theorems.height_conjecture_sharp` | **F** | Statements.lean:2717 | T/FaltingsHeight.lean:73 | Check.lean:1195 | AbelianVariety AbelianVariety/Basic.lean:32 · HasGoodReductionAt AbelianVariety/Basic.lean:169 · stableFaltingsHeight AbelianVariety/FaltingsHeight.lean:137
`Theorems.finite_setOf_not_hasGoodReductionAt` | **F** | Statements.lean:2726 | T/FaltingsHeight.lean:84 | Check.lean:1201 | AbelianVariety AbelianVariety/Basic.lean:32 · HasGoodReductionAt AbelianVariety/Basic.lean:169
`Theorems.exists_regular_topForm` | **F** | Statements.lean:2733 | T/FaltingsHeight.lean:91 | Check.lean:1207 | AbelianVariety AbelianVariety/Basic.lean:32 · Regular AbelianVariety/FaltingsHeight.lean:64 · TopFormModel AbelianVariety/FaltingsHeight.lean:33
`Theorems.exists_isFunctionFieldOver` | **F** | Statements.lean:2741 | T/FaltingsHeight.lean:99 | Check.lean:1213 | AbelianVariety AbelianVariety/Basic.lean:32 · IsFunctionFieldOver AbelianVariety/FaltingsHeight.lean:113
`Theorems.faltingsHeightOver_eq_arakelovDegree` | **F** | Statements.lean:2750 | T/FaltingsHeight.lean:108 | Check.lean:1219 | AbelianVariety AbelianVariety/Basic.lean:32 · IsFunctionFieldOver AbelianVariety/FaltingsHeight.lean:113 · Regular AbelianVariety/FaltingsHeight.lean:64
`Theorems.faltingsHeightOver_eq_of_isNeron` | **W** | Statements.lean:2764 | T/FaltingsHeight.lean:122 | Check.lean:1225 | AbelianVariety AbelianVariety/Basic.lean:32 · IsFunctionFieldOver AbelianVariety/FaltingsHeight.lean:113 · IsNeron AbelianVariety/FaltingsHeight.lean:172
`Theorems.faltingsHeightOver_comp_le` | **F** | Statements.lean:2776 | T/FaltingsHeight.lean:135 | Check.lean:1231 | AbelianVariety AbelianVariety/Basic.lean:32 · faltingsHeightOver AbelianVariety/FaltingsHeight.lean:124
`Theorems.isGLB_stableFaltingsHeight` | **F** | Statements.lean:2783 | T/FaltingsHeight.lean:144 | Check.lean:1237 | AbelianVariety AbelianVariety/Basic.lean:32 · faltingsHeightOver AbelianVariety/FaltingsHeight.lean:124 · stableFaltingsHeight AbelianVariety/FaltingsHeight.lean:137
`Theorems.faltingsHeightOver_eq_stableFaltingsHeight` | **W** | Statements.lean:2793 | T/FaltingsHeight.lean:154 | Check.lean:1243 | AbelianVariety AbelianVariety/Basic.lean:32 · HasQuasiFiniteMultiplication AbelianVariety/SemiabelianReduction.lean:80 · HasSemiabelianReduction AbelianVariety/SemiabelianReduction.lean:70
`Theorems.stableFaltingsHeight_eq_arakelovDegree` | **W** | Statements.lean:2806 | T/FaltingsHeight.lean:167 | Check.lean:1249 | AbelianVariety AbelianVariety/Basic.lean:32 · HasQuasiFiniteMultiplication AbelianVariety/SemiabelianReduction.lean:80 · HasSemiabelianReduction AbelianVariety/SemiabelianReduction.lean:70

</details>

<details><summary>LangSilverman · 9 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.lang_silverman` | **W** | Statements.lean:2834 | T/LangSilverman.lean:29 | Check.lean:1255 | AbelianVariety AbelianVariety/Basic.lean:32 · Embedding AbelianVariety/Basic.lean:124 · RationalPoint AbelianVariety/Basic.lean:68
`Theorems.lang_silverman_explicit` | **W** | Statements.lean:2846 | T/LangSilverman.lean:48 | Check.lean:1260 | AbelianVariety AbelianVariety/Basic.lean:32 · Embedding AbelianVariety/Basic.lean:124 · Generates AbelianVariety/CanonicalHeight.lean:29
`Theorems.lang_silverman_bad_primes` | **W** | Statements.lean:2857 | T/LangSilverman.lean:62 | Check.lean:1266 | AbelianVariety AbelianVariety/Basic.lean:32 · Embedding AbelianVariety/Basic.lean:124 · Generates AbelianVariety/CanonicalHeight.lean:29
`Theorems.lang_silverman_regulator` | **W** | Statements.lean:2870 | T/LangSilverman.lean:77 | Check.lean:1272 | AbelianVariety AbelianVariety/Basic.lean:32 · Embedding AbelianVariety/Basic.lean:124 · Generates AbelianVariety/CanonicalHeight.lean:29
`Theorems.canonical_height_gap` | **W** | Statements.lean:2882 | T/LangSilverman.lean:92 | Check.lean:1278 | AbelianVariety AbelianVariety/Basic.lean:32 · Embedding AbelianVariety/Basic.lean:124 · RationalPoint AbelianVariety/Basic.lean:68
`Theorems.canonical_height_gap_explicit` | **W** | Statements.lean:2891 | T/LangSilverman.lean:107 | Check.lean:1284 | AbelianVariety AbelianVariety/Basic.lean:32 · Embedding AbelianVariety/Basic.lean:124 · RationalPoint AbelianVariety/Basic.lean:68
`Theorems.canonical_height_count` | **W** | Statements.lean:2900 | T/LangSilverman.lean:117 | Check.lean:1290 | AbelianVariety AbelianVariety/Basic.lean:32 · Embedding AbelianVariety/Basic.lean:124 · RationalPoint AbelianVariety/Basic.lean:68
`Theorems.tendsto_canonicalHeight` | **F** | Statements.lean:2908 | T/LangSilverman.lean:126 | Check.lean:1296 | AbelianVariety AbelianVariety/Basic.lean:32 · Embedding AbelianVariety/Basic.lean:124 · RationalPoint AbelianVariety/Basic.lean:68
`Theorems.canonicalHeight_parallelogram` | **F** | Statements.lean:2914 | T/LangSilverman.lean:132 | Check.lean:1302 | AbelianVariety AbelianVariety/Basic.lean:32 · Embedding AbelianVariety/Basic.lean:124 · RationalPoint AbelianVariety/Basic.lean:68

</details>

<details><summary>ZilberPink · 19 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.zilber_pink` | **W** | Statements.lean:2935 | T/ZilberPink.lean:29 | Check.lean:1308 | HermitianDatum Shimura/Pure.lean:30 · IsOptimal Shimura/OptimalSubvariety.lean:49 · IsSubvariety Shimura/OptimalSubvariety.lean:23
`Theorems.zilber_pink_atypical` | **W** | Statements.lean:2945 | T/ZilberPink.lean:39 | Check.lean:1313 | HermitianDatum Shimura/Pure.lean:30 · IsAtypical Shimura/OptimalSubvariety.lean:56
`Theorems.zilber_pink_not_dense` | **W** | Statements.lean:2956 | T/ZilberPink.lean:51 | Check.lean:1319 | HermitianDatum Shimura/Pure.lean:30 · IsSpecialClosure Shimura/OptimalSubvariety.lean:64
`Theorems.andre_oort` | **W** | Statements.lean:2968 | T/ZilberPink.lean:64 | Check.lean:1325 | HermitianDatum Shimura/Pure.lean:30 · IsSubvariety Shimura/OptimalSubvariety.lean:23
`Theorems.andre_oort_maximal` | **W** | Statements.lean:2978 | T/ZilberPink.lean:74 | Check.lean:1330 | HermitianDatum Shimura/Pure.lean:30 · IsMaximalSpecial Shimura/OptimalSubvariety.lean:61
`Theorems.zilber_pink_effective` | **W** | Statements.lean:2989 | T/ZilberPink.lean:86 | Check.lean:1336 | HermitianDatum Shimura/Pure.lean:30 · IsOptimal Shimura/OptimalSubvariety.lean:49
`Theorems.shimura_exists_model` | **W** | Statements.lean:3004 | T/ZilberPink.lean:101 | Check.lean:1342 | FrameMatrix Shimura/Mixed.lean:146 · HermitianDatum Shimura/Pure.lean:30
`Theorems.zilber_pink_heights` | **W** | Statements.lean:3017 | T/ZilberPink.lean:114 | Check.lean:1348 | AlgebraicOfSize Size/Coefficients.lean:25 · HermitianDatum Shimura/Pure.lean:30
`Theorems.zilber_pink_polynomial` | **W** | Statements.lean:3037 | T/ZilberPink.lean:135 | Check.lean:1354 | ComplexityAtMost Shimura/Model.lean:70 · FinitelyGeneratedOfDegree Size/Coefficients.lean:65
`Theorems.zilber_pink_mixed` | **W** | Statements.lean:3057 | T/ZilberPink.lean:157 | Check.lean:1360 | IsOptimal Shimura/OptimalSubvariety.lean:49 · IsSubvariety Shimura/OptimalSubvariety.lean:23 · MixedShimuraDatum Shimura/Mixed.lean:84
`Theorems.zilber_pink_mixed_atypical` | **W** | Statements.lean:3065 | T/ZilberPink.lean:165 | Check.lean:1366 | IsAtypical Shimura/OptimalSubvariety.lean:56 · IsSpecial Shimura/Mixed.lean:219 · IsSubvariety Shimura/OptimalSubvariety.lean:23
`Theorems.zilber_pink_mixed_not_dense` | **W** | Statements.lean:3076 | T/ZilberPink.lean:177 | Check.lean:1372 | IsSpecial Shimura/Mixed.lean:219 · IsSpecialClosure Shimura/OptimalSubvariety.lean:64 · IsSubvariety Shimura/OptimalSubvariety.lean:23
`Theorems.andre_oort_mixed` | **W** | Statements.lean:3088 | T/ZilberPink.lean:190 | Check.lean:1378 | IsSpecial Shimura/Mixed.lean:219 · IsSubvariety Shimura/OptimalSubvariety.lean:23 · MixedShimuraDatum Shimura/Mixed.lean:84
`Theorems.andre_oort_mixed_maximal` | **W** | Statements.lean:3098 | T/ZilberPink.lean:200 | Check.lean:1384 | IsMaximalSpecial Shimura/OptimalSubvariety.lean:61 · IsSpecial Shimura/Mixed.lean:219 · IsSubvariety Shimura/OptimalSubvariety.lean:23
`Theorems.zilber_pink_mixed_effective` | **W** | Statements.lean:3109 | T/ZilberPink.lean:212 | Check.lean:1390 | IsOptimal Shimura/OptimalSubvariety.lean:49 · MixedShimuraDatum Shimura/Mixed.lean:84 · aut Shimura/Mixed.lean:125
`Theorems.zilber_pink_mixed_heights` | **W** | Statements.lean:3128 | T/ZilberPink.lean:231 | Check.lean:1396 | HeightAtMost Size/Coefficients.lean:30 · IsCutOutOfSize Size/Coefficients.lean:50 · IsOptimal Shimura/OptimalSubvariety.lean:49
`Theorems.shimura_subvarieties` | **F** | Statements.lean:3144 | T/ZilberPink.lean:249 | Check.lean:1402 | HermitianDatum Shimura/Pure.lean:30 · IsSpecial Shimura/Mixed.lean:219 · IsSpecialClosure Shimura/OptimalSubvariety.lean:64
`Theorems.shimura_congruence_subgroup` | **F** | Statements.lean:3155 | T/ZilberPink.lean:261 | Check.lean:1408 | HermitianDatum Shimura/Pure.lean:30 · aut Shimura/Mixed.lean:125 · aut Shimura/Pure.lean:50
`Theorems.mixed_shimura_subvarieties` | **F** | Statements.lean:3164 | T/ZilberPink.lean:270 | Check.lean:1414 | IsSpecial Shimura/Mixed.lean:219 · IsSpecialClosure Shimura/OptimalSubvariety.lean:64 · IsSubvariety Shimura/OptimalSubvariety.lean:23

</details>

<details><summary>Sanity · 46 statements</summary>

Declaration | Tier | Proposition | Proof | Wrapper | Definition landmarks
---|---|---|---|---|---
`Theorems.exists_smoothCurve_isPlaneModel` | **F** | Statements.lean:3187 | T/Sanity.lean:40 | Check.lean:1420 | IsPlaneModel Curve/PlaneModel.lean:31 · SmoothCurve Curve/Basic.lean:29
`Theorems.exists_iso_of_isPlaneModel` | **F** | Statements.lean:3194 | T/Sanity.lean:50 | Check.lean:1426 | IsPlaneModel Curve/PlaneModel.lean:31 · SmoothCurve Curve/Basic.lean:29
`Theorems.exists_isPlaneModel_superelliptic` | **F** | Statements.lean:3204 | T/Sanity.lean:59 | Check.lean:1432 | IsPlaneModel Curve/PlaneModel.lean:31 · SmoothCurve Curve/Basic.lean:29 · genus Curve/Basic.lean:62
`Theorems.exists_isGoodOutside` | **F** | Statements.lean:3213 | T/Sanity.lean:72 | Check.lean:1438 | IsGoodOutside Curve/Basic.lean:84 · SmoothCurve Curve/Basic.lean:29
`Theorems.riemannRoch_genus` | **F** | Statements.lean:3223 | T/Sanity.lean:82 | Check.lean:1444 | SmoothCurve Curve/Basic.lean:29 · genus Curve/Basic.lean:62
`Theorems.exists_isBaseChange` | **F** | Statements.lean:3232 | T/Sanity.lean:96 | Check.lean:1450 | IsBaseChange Curve/Basic.lean:72 · SmoothCurve Curve/Basic.lean:29
`Theorems.genus_eq_of_isBaseChange` | **F** | Statements.lean:3238 | T/Sanity.lean:101 | Check.lean:1456 | IsBaseChange Curve/Basic.lean:72 · SmoothCurve Curve/Basic.lean:29 · genus Curve/Basic.lean:62
`Theorems.isModel_iff_fibres` | **F** | Statements.lean:3248 | T/Sanity.lean:110 | Check.lean:1462 | IsNode Curve/Nodal.lean:112 · SmoothCurve Curve/Basic.lean:29 · IsModel Curve/Nodal.lean:72
`Theorems.exists_isModel_localRing` | **F** | Statements.lean:3260 | T/Sanity.lean:125 | Check.lean:1468 | SmoothCurve Curve/Basic.lean:29 · IsModel Curve/Nodal.lean:72
`Theorems.isThick_spec` | **F** | Statements.lean:3271 | T/Sanity.lean:157 | Check.lean:1474 | IsThick Curve/Nodal.lean:123 · Node Curve/Nodal.lean:128 · SmoothCurve Curve/Basic.lean:29
`Theorems.existsUnique_generator` | **F** | Statements.lean:3284 | T/Sanity.lean:171 | Check.lean:1479 | IsChart Curve/Nodal.lean:51 · SmoothCurve Curve/Basic.lean:29 · IsModel Curve/Nodal.lean:72
`Theorems.mass_pos_and_lt_top` | **F** | Statements.lean:3293 | T/Sanity.lean:185 | Check.lean:1485 | SmoothCurve Curve/Basic.lean:29 · pluriforms Curve/Pluriform.lean:43 · IsModel Curve/Nodal.lean:72
`Theorems.integral_eq_mul_mass` | **F** | Statements.lean:3302 | T/Sanity.lean:202 | Check.lean:1491 | SmoothCurve Curve/Basic.lean:29 · IsModel Curve/Nodal.lean:72
`Theorems.mem_globalSections_iff_local` | **F** | Statements.lean:3310 | T/Sanity.lean:210 | Check.lean:1497 | GlobalSections Curve/Arakelov.lean:55 · IsGenerator Curve/Nodal.lean:88 · SmoothCurve Curve/Basic.lean:29
`Theorems.span_globalSections` | **F** | Statements.lean:3320 | T/Sanity.lean:222 | Check.lean:1503 | GlobalSections Curve/Arakelov.lean:55 · SmoothCurve Curve/Basic.lean:29 · pluriforms Curve/Pluriform.lean:43
`Theorems.finrank_globalSections` | **F** | Statements.lean:3329 | T/Sanity.lean:246 | Check.lean:1509 | GlobalSections Curve/Arakelov.lean:55 · SmoothCurve Curve/Basic.lean:29 · genus Curve/Basic.lean:62
`Theorems.hodgeDegree_spec` | **F** | Statements.lean:3340 | T/Sanity.lean:263 | Check.lean:1515 | GlobalSections Curve/Arakelov.lean:55 · IsFrame Curve/Arakelov.lean:61 · IsFrame Curve/Family.lean:33
`Theorems.reductionWeight_le` | **F** | Statements.lean:3353 | T/Sanity.lean:281 | Check.lean:1521 | HasGoodReduction Curve/Basic.lean:78 · Node Curve/Nodal.lean:128 · SmoothCurve Curve/Basic.lean:29
`Theorems.exists_isStable` | **F** | Statements.lean:3366 | T/Sanity.lean:296 | Check.lean:1527 | IsStable Curve/Nodal.lean:97 · SmoothCurve Curve/Basic.lean:29 · genus Curve/Basic.lean:62
`Theorems.exists_isWeilFunction` | **F** | Statements.lean:3372 | T/Sanity.lean:305 | Check.lean:1532 | Divisor Variety/SmoothProper.lean:104 · IsWeilFunction Variety/WeilFunction.lean:44 · LocalHeight Variety/WeilFunction.lean:35
`Theorems.finite_setOf_weilFunction_ne_zero` | **F** | Statements.lean:3383 | T/Sanity.lean:315 | Check.lean:1538 | Divisor Variety/SmoothProper.lean:104 · IsWeilFunction Variety/WeilFunction.lean:44 · LocalHeight Variety/WeilFunction.lean:35
`Theorems.proximity_add_truncatedCount_le_height` | **F** | Statements.lean:3392 | T/Sanity.lean:324 | Check.lean:1544 | Divisor Variety/SmoothProper.lean:104 · IsWeilFunction Variety/WeilFunction.lean:44 · LocalHeight Variety/WeilFunction.lean:35
`Theorems.exists_abs_height_sub_height_le` | **F** | Statements.lean:3401 | T/Sanity.lean:332 | Check.lean:1550 | Divisor Variety/SmoothProper.lean:104 · IsWeilFunction Variety/WeilFunction.lean:44 · LocalHeight Variety/WeilFunction.lean:35
`Theorems.exists_presentation` | **F** | Statements.lean:3411 | T/Sanity.lean:342 | Check.lean:1556 | Divisor Variety/SmoothProper.lean:104 · IsBig Variety/SmoothProper.lean:126 · IsCanonical Variety/SmoothProper.lean:136
`Theorems.isClosed_exceptional_and_ne_univ` | **F** | Statements.lean:3418 | T/Sanity.lean:349 | Check.lean:1562 | Divisor Variety/SmoothProper.lean:104 · Presentation Variety/Presentation.lean:91 · SmoothProperVariety Variety/SmoothProper.lean:43
`Theorems.exists_hasModulus` | **F** | Statements.lean:3426 | T/Sanity.lean:357 | Check.lean:1568 | Divisor Variety/SmoothProper.lean:104 · HasModulus Variety/Presentation.lean:73 · IsWeilFunction Variety/WeilFunction.lean:44
`Theorems.neg_le_height_big` | **F** | Statements.lean:3437 | T/Sanity.lean:368 | Check.lean:1574 | Divisor Variety/SmoothProper.lean:104 · HasModulus Variety/Presentation.lean:73 · LocalHeight Variety/WeilFunction.lean:35
`Theorems.exists_projectiveLine_vojta_terms` | **F** | Statements.lean:3454 | T/Sanity.lean:393 | Check.lean:1580 | Divisor Variety/SmoothProper.lean:104 · IsBig Variety/SmoothProper.lean:126 · IsCanonical Variety/SmoothProper.lean:136
`Theorems.isLogGeneralType_empty_iff_isGeneralType` | **F** | Statements.lean:3473 | T/Sanity.lean:418 | Check.lean:1586 | IsGeneralType Variety/GeneralType.lean:73 · IsLogGeneralType Variety/LogGeneralType.lean:41
`Theorems.not_isBrodyHyperbolic_projectiveLine` | **F** | Statements.lean:3479 | T/Sanity.lean:423 | Check.lean:1592 | IsBrodyHyperbolic Variety/Hyperbolic.lean:23
`Theorems.isHyperbolicModulo_of_isBrodyHyperbolic` | **F** | Statements.lean:3485 | T/Sanity.lean:433 | Check.lean:1598 | IsBrodyHyperbolic Variety/Hyperbolic.lean:23 · IsHyperbolicModulo Variety/Hyperbolic.lean:44
`Theorems.eventually_algebraicPolySizeLE` | **F** | Statements.lean:3495 | T/Sanity.lean:443 | Check.lean:1604 | AlgebraicPolySizeLE Size/Variety.lean:26
`Theorems.exists_eventually_isGenericPointOfSize` | **F** | Statements.lean:3504 | T/Sanity.lean:451 | Check.lean:1610 | IsGenericPointOfSize Size/Variety.lean:38
`Theorems.isLogGeneralType_projectiveLine_three_points` | **F** | Statements.lean:3514 | T/Sanity.lean:461 | Check.lean:1616 | IsLogGeneralType Variety/LogGeneralType.lean:41 · commonZeroValuations Variety/GenericPoint.lean:43
`Theorems.exists_fermatCurve_isGeneralType` | **F** | Statements.lean:3523 | T/Sanity.lean:470 | Check.lean:1622 | IsGeneralType Variety/GeneralType.lean:73 · ProjVariety Variety/Projective.lean:25
`Theorems.not_isGeneralType_projectiveSpace` | **F** | Statements.lean:3532 | T/Sanity.lean:482 | Check.lean:1628 | IsGeneralType Variety/GeneralType.lean:73 · ProjVariety Variety/Projective.lean:25
`Theorems.dominatesGeneralType_cone` | **F** | Statements.lean:3541 | T/Sanity.lean:506 | Check.lean:1634 | DominatesGeneralType Variety/Affine.lean:35 · IsGeneralType Variety/GeneralType.lean:73 · ProjVariety Variety/Projective.lean:25
`Theorems.special_orbit_iff_exists_commutative` | **F** | Statements.lean:3551 | T/Sanity.lean:530 | Check.lean:1640 | HermitianDatum Shimura/Pure.lean:30 · IsSpecial Shimura/Mixed.lean:219 · realSpan Shimura/LieLattice.lean:39
`Theorems.exists_siegel_datum` | **F** | Statements.lean:3566 | T/Sanity.lean:545 | Check.lean:1646 | HermitianDatum Shimura/Pure.lean:30
`Theorems.exists_modularCurve_datum` | **F** | Statements.lean:3587 | T/Sanity.lean:576 | Check.lean:1652 | HermitianDatum Shimura/Pure.lean:30 · IsSpecial Shimura/Mixed.lean:219
`Theorems.exists_mixedShimura_torus` | **F** | Statements.lean:3604 | T/Sanity.lean:605 | Check.lean:1658 | IsSpecial Shimura/Mixed.lean:219 · MixedShimuraDatum Shimura/Mixed.lean:84 · OrbitEquivalent Shimura/Mixed.lean:211
`Theorems.exists_mixedShimura_ellipticFamily` | **F** | Statements.lean:3624 | T/Sanity.lean:627 | Check.lean:1664 | MixedShimuraDatum Shimura/Mixed.lean:84
`Theorems.fermatHypersurface_hasGoodReduction` | **F** | Statements.lean:3639 | T/Sanity.lean:647 | Check.lean:1670 | HasGoodReduction Variety/Hypersurface.lean:37
`Theorems.projectiveSpace_isSmoothVariety` | **F** | Statements.lean:3648 | T/Sanity.lean:664 | Check.lean:1676 | HasSmoothReduction Variety/SmoothProjective.lean:87 · IsSmoothVariety Variety/SmoothProjective.lean:73
`Theorems.exists_isGenericZero` | **F** | Statements.lean:3656 | T/Sanity.lean:684 | Check.lean:1682 | IsGenericZero Variety/SmoothProjective.lean:96 · IsSmoothVariety Variety/SmoothProjective.lean:73
`Theorems.isOfGeneralType_of_isCanonicallyPolarised` | **F** | Statements.lean:3665 | T/Sanity.lean:694 | Check.lean:1688 | IsCanonicallyPolarised Variety/SmoothProjective.lean:163 · IsOfGeneralType Variety/SmoothProjective.lean:149 · IsSmoothVariety Variety/SmoothProjective.lean:73

</details>

<details><summary>Bridge cross-check, one terminal named theorem per file by source order</summary>

```text
src/Theorems/Bridge/AbcNumberField.lean:27 logHeight₁_le_sum
src/Theorems/Bridge/CubeSubSquare.lean:152 exists_finite_cube_sub_sq_primeFactors_subset
src/Theorems/Bridge/Curves.lean:139 absLogHeight₁_le_of_points_at_infinity
src/Theorems/Bridge/CyclotomicZeta.lean:134 re_eq_half_of_LFunction_eq_zero
src/Theorems/Bridge/DatumIso.lean:119 isArithmetic_map
src/Theorems/Bridge/FermatCurve.lean:102 exists_fermatCurve
src/Theorems/Bridge/FermatEquation.lean:53 generalized_fermat
src/Theorems/Bridge/FermatForms.lean:64 isGeneralType_of_pow_add_pow_eq_one
src/Theorems/Bridge/GeneralizedFermat.lean:70 mul_mul_pow_le_pow
src/Theorems/Bridge/MixedShimura.lean:592 ellipticMatrix_bracket
src/Theorems/Bridge/ModularCurve.lean:177 special_orbit_iff_quadratic
src/Theorems/Bridge/MultiplicativeGroup.lean:23 hasCoordinates_unitPoint
src/Theorems/Bridge/Northcott.lean:48 finite_setOf_logHeight_le
src/Theorems/Bridge/ProjectiveLine.lean:456 bijOn_value
src/Theorems/Bridge/ProjectiveLineHeights.lean:159 exists_abs_sub_abc_le
src/Theorems/Bridge/PureShimura.lean:29 special_orbit_iff
src/Theorems/Bridge/Radical.lean:79 pow_modEq_one_of_wieferich
src/Theorems/Bridge/RationalApproximation.lean:73 one_le_height_sq_mul_prod_padicNorm
src/Theorems/Bridge/Reduction.lean:56 exists_scaling_dvd_of_hasGoodReduction
src/Theorems/Bridge/SiegelDescent.lean:189 finite_isSquare_eval_of_double
src/Theorems/Bridge/SiegelModuli.lean:262 complexStructure_upperHalfPlaneHomeomorph
src/Theorems/Bridge/SmallRadical.lean:116 finite_primeFactors_eq
src/Theorems/Bridge/Subspace.lean:133 exists_numberField_forall_mem_range
src/Theorems/Bridge/ThreePoints.lean:35 isLogGeneralType_three_points
src/Theorems/Bridge/Thue.lean:88 eventually_lt_pow_mul_norm_aeval_div
src/Theorems/Bridge/VarietySize.lean:142 exists_eventually_isGenericPointOfSize
src/Theorems/Bridge/WeilFunction.lean:92 exists_abs_height_sub_height_le
```
</details>


## 2. Six layers of generative analysis

### L1. What survives a change of representation?

The recurring move is to **preserve an obstruction while changing the cost of measuring it**. A prospective counterexample must carry independent directions, sections or coordinates. Encode them in a filtration, control the cost of their joint realization, then force a relation if there are too many. The relation has to survive passage back to the original object. Nonvanishing on the ambient variety is just as important as vanishing on the sample. This is a reading of several proofs, not a claim that they instantiate one Lean theorem.

| Site | What can be reused and what can fail |
|---|---|
| `src/New/Foundations/Filtration/QuotientVolume.lean:78,124` | `pair_sup_sub_pair_le` and `mul_relVal_le_submodularGap` turn a defect of additivity into quantitative control. A generalization should preserve the inequality for the defect before trying to preserve any arithmetic interpretation. |
| `src/New/Seed/Main.lean:95,116` | `reducesVertices_of_not_hasNonTreeFunctional` makes the contrary hypothesis reduce a combinatorial witness. `hasNonTreeFunctional` is the useful output. Another construction could supply that witness independently. |
| `src/New/Model/Geodesic/Main.lean:91,100,133`, `src/New/Model/Adelic/Main.lean:83` | `Functional.IsMinimal.obeysLiouville` separates optimization from the inequality. `exists_obeysLiouville` and `AdelicModel.nonempty` identify existence obligations. Removing compactness requires a replacement existence argument or a stable approximate minimizer. |
| `src/New/ModP/SpectralMeasure/Defs.lean:121–139`, `src/New/ModP/SpectralMeasure/Main.lean:105` | `exists_spectralMeasure` packages measurable cuts as indicators. Dimension scales with level, restriction respects reduction, and saturation reads off weights. A histogram of dimensions alone loses intersections. |
| `src/New/Lift/FullNorm/Interpolation.lean:45,57,73,117,161`, `src/New/Lift/Height/DigitPoints.lean:48,81` | `IsDegreeBalancedBy.forcesLocalParabolicDegree` supplies the local inequality. `HasFullNorm.fibre_hnFiltration_eq_digitPoint` identifies the fibre. Independence and cuts control height separately. One can vary the interpolation scheme if both comparisons survive. |
| `src/New/WittVanishing/FractionHeight/OneStep.lean:3`, `src/New/WittVanishing/JetDuality/Main.lean:3` | The fraction estimate imports interpolation and jet duality imports digit weights. A replacement must certify simultaneous jet conditions at affordable height. Just counting scalar constraints loses their weighted orders. |
| `src/New/Zeta/HeightUpperBound/Jets.lean:1,3`, `src/New/Zeta/PrimeSide/WindowStack.lean:2` | Fibre height and interpolation control jets while the prime side imports digit-profile integration. Their analytic use is distinct from the Witt vanishing route. The exported zero assertion is at T/Riemann.lean:21. |
| `src/New/Vojta/TangentVectors/Atlas.lean:2`, `src/New/Vojta/ShortBasis/Main.lean:57,75,107` | `exists_degreeHeightScale` and `exists_genericPoint` put a complexity ceiling on the genericity test. A tangent direction must avoid annihilation by the wrong equations. A certificate for only the required degrees could replace unrestricted genericity. |
| `src/New/GeneralType/BigPairs/DimensionInduction.lean:2`, `src/New/GeneralType/UniformBounds/Points.lean:45,78,96,107` | A generic point of Lang dimension zero cannot satisfy dominance. Failure of bounded-degree density produces a proper equation. `exists_cover_not_dominatesGeneralType` permits residual components where induction must stop. |
| `src/New/Abelian/ThetaBound/Main.lean:2`, `src/New/Abelian/ThetaBound/Szpiro.lean:2` | The theta estimates import log-Jacobian and projective inequalities. This suggests replacing a theta presentation by another with comparable local distortion. The height comparison remains an obligation, as Statements.lean:2750,2783 illustrate. |
| `src/New/Faltings/Cosets/UenoForms.lean:2–3`, `src/New/Faltings/Cosets/OffCosets.lean:3` | Boundary primes and small tensors enter before dimension induction. A translated subgroup is a genuine terminal case. To extract a point count one must separately bound its intersection with the allowed group (Statements.lean:2374,2387). |
| `src/New/Curves/CanonicalClass/Frame/Existence.lean:9`, `src/New/Curves/SharpMordell/PointedCurve/HeightBound/Main.lean:4`, `src/New/Curves/Shafarevich/Main.lean:5` | Derivations, Jacobian bounds and Galois descent do different jobs. An estimate after extension still needs descent before it counts classes over the original field. |
| `src/New/Shimura/CanonicalTower/Szpiro.lean:3,144,176,320` | `hasBigPluricanonicalSystem` turns Wronskian information into sections. `absLogHeight_le_of_not_exceptional` retains an exceptional locus. `Model.SizeLE.hasSzpiroBound` is the interface to try on another tower. |
| `src/New/Period/SplitPrimes/FrobeniusDensity.lean:10,86–94`, `src/New/Period/AlgebraicPoint/Coordinates.lean:1–3` | `exists_isFrobenius_pow_mem_coset` supplies an avoiding place with a power in the desired coset. The exponent matters. This does not count primes having a prescribed Frobenius element. |
| `src/New/Mixed/Optimal.lean:107,164,195,249,279`, `src/New/Mixed/ThetaModel/Torsion.lean:5` | `isSmallFamily_of_isOptimal` and `hasSmallHulls` move from optimality to bounded geometric descriptions. `hasSparseGaps` is a separate constraint. Changing the unipotent part requires checking both bounds and dimension (Statements.lean:3164). |
| `src/New/Corollaries/ManyTermAbc/Flag.lean:5–20`, `src/New/Corollaries/ManyTermAbc/Main.lean:105–121` | `IsOsculating.height_le` prices the rows of a substitute Wronskian. Maximality forces invariance under derivative-like maps. The relevant saving for powers comes from counting a prime once across rows. |
| `src/New/Extras/ArithmeticQuotients.lean:70,107,123`, `src/New/Extras/MumfordTate.lean:501,537` | Model existence and Lie-algebra comparisons are available separately from the 287 wrappers. Preserve the projection and inclusion direction when transporting them (Check.lean:1708–1714). |
| `src/Theorems/Bridge/ProjectiveLineHeights.lean:159`, `src/Theorems/Bridge/CyclotomicZeta.lean:134` | `exists_abs_sub_abc_le` and `re_eq_half_of_LFunction_eq_zero` illustrate the last step. Control a bounded discrepancy in one case and isolate a factor in the other. |

### L2. Minimal-axiom stripping

These are sufficient interfaces suggested by the cited consumers. Logical minimality would require independent proofs or countermodels.

* **ModP → Lift.** Keep the lattice operations on cuts, `val_part`, `restrict_part_le` and the saturation rule (N/ModP/SpectralMeasure/Defs.lean:121–139). Add degree balance and the full-norm hypothesis only where used (N/Lift/FullNorm/Interpolation.lean:57–73,161). Test independence by taking two equal nontrivial cuts versus two disjoint cuts of equal mass. Identical marginal dimensions give different dimensions of the meet.
* **Lift → Period.** At the remote consumer the input is a split-prime result through Zeta (N/Zeta/HeightUpperBound/Jets.lean:1–3, N/Period/SplitPrimes/FrobeniusDensity.lean:10,86–94). For that use, an oracle returning a bounded avoiding place, integrality and the coset-power witness would suffice. It must work for each admissible forbidden set, with controlled index, inertia and generating data. A qualitative infinitude proof loses the bound.
* **Period → Vojta.** There is no such import obligation. The minimal Period input is empty. The actual inputs are Witt vanishing and jet elimination (N/Vojta/Abc/WittVanishingOnLine.lean:1–2, N/Vojta/TangentVectors/Jet/Elimination.lean:2). Replacing them with prime distribution would require a new implication.
* **Vojta → Shimura.** Separate the short-basis and hypersurface inputs to GeneralType (N/GeneralType/BigPairs/LogTensorBound.lean:5, DimensionInduction.lean:2) from the abelian theta input (N/Shimura/SiegelVariety/Bounds.lean:4). A tower with a certified height bound can enter downstream without reproducing its Wronskian proof. One still owes the orbit arguments and the late import at N/Shimura/ZilberPink/Main.lean:3.

### L3. Drop one constraint at a time

**Coordinates.** N/GeneralType/UniformBounds/Cover.lean:51 defines `points Ω X` by membership of each coordinate. In Points.lean:71–81 the ambient field k is algebraic over a characteristic-zero k₀ admitting rational specializations, and the rank of span Ω over k₀, ambient dimension and defining degrees are bounded by g. Thus Ω can be a union of infinitely many subsets of one finite-dimensional space. Even the *same* polynomial works for all of them by applying the theorem once to the span. A union of fields each of degree two need not have bounded joint span. The quantifier swap fails there. For k = ℂ take k₀ generated by a transcendence basis and use `AlgebraicIndependent.specializesToRat` (src/Lib/Elimination/Specialization/NumberFieldPoint.lean:104–110). Choosing ℚ alone would violate algebraicity.

**Degree and dimension.** For a single projective chart, N/GeneralType/Heights/Projective.lean:228–235 gives `exists_hypersurface` simultaneously for fields of bounded degree and discriminant. Statements.lean:1889 drops number fields in exchange for finiteness off a fixed equation. Dropping positive dimension from :1877 fails on one rational point. Dropping genus ≥2 from :1277 fails on the projective line. A rational line on a surface rules out a total point count but leaves a proper exceptional locus possible (:2000).

**Compactness and arithmetic.** The finite-order comparisons `dim_parabolicSections_eq_sum` and `fibre_harderNarasimhanFiltration_naturality` (N/Foundations/Sections/HarderNarasimhan.lean:326,371) are available before number-field heights. Removing arithmetic from the final inequality would lose finite prime support and the discriminant term (N/Corollaries/ManyTermAbc/Main.lean:105–121). Removing existence of an optimizer leaves a conditional Liouville implication (N/Model/Geodesic/Main.lean:100).

### L4. Locate the loss and try a bypass

1. The row costs 0 through n−1 sum to n choose 2. At five terms the resulting coefficient is 6 versus the proposed 5 (T/AbcManyTerms.lean:24–27). Reducing ε cannot close that gap. A bypass for specific inputs is to price the *union* of prime supports, giving credit for coincidences (§3.1). A universal improvement would need a cheaper flag or a new dependence among its rows.
2. In Statements.lean:136,160 the field cost moves from a degree-dependent double exponential to a discriminant coefficient and degree error. Neither permits taking a supremum over all fields for free. For the distance problem avoid composita by bounding linear span. For an S-unit problem record only primes actually used (§3.5).
3. The tower in Statements.lean:468 affects the onset of expansion. The rank exponent in :2900 affects the growth rate even after onset. Enlarging the threshold cannot remove rank. For overlap one can instead make the small intersection itself the expanding set (§3.3).
4. A bounded normal at Statements.lean:936–953 still leaves a hyperplane of solutions. Uniformly bounded descriptions at :1984 still leave residual varieties. Recurse only with a strict dimension drop and a new hypothesis on each surviving component.

### L5. Future-back inversion and higher-order residuals

Start with the desired output, a single polynomial on the **observed** coordinates. Work backwards through a finite free cover. If the relation upstairs is nonzero in a domain, multiplication by it has nonzero determinant over the base fraction field. Its determinant vanishes on the projected sample. This suggests exporting a degree-controlled norm lemma alongside N/GeneralType/UniformBounds/Points.lean:78. For a projection with positive-dimensional fibres the same inference fails, as the graph of a section can project surjectively.

A second reusable operation is to carry a *family* of residual constraints. At Statements.lean:468 replace X by the common core of many additive and multiplicative tests. Any one pair bounds the core, and minimizing over pairs costs no union bound. At Statements.lean:971 encode simultaneous zeros by a sum of squares before applying the decision procedure. Both operations trade a family of outputs for one witness. Their failure modes differ. Expansion requires nonempty test sets and the sum-of-squares argument requires an ordered coefficient ring.

### L6. Bedrock and transfer tests

A generic-point argument ends when the residual component no longer dominates a positive-dimensional general-type object (N/GeneralType/UniformBounds/Points.lean:45,96). A coset argument ends at a subgroup translate (Statements.lean:2374,2387). A Frobenius-power witness ends before a density estimate (N/Period/SplitPrimes/FrobeniusDensity.lean:86–94). Each boundary admits a concrete test. Try a line, an infinite subgroup, or the identity coset with a power killing the finite quotient. Better constants alone cannot distinguish these cases. The remaining mathematical work concerns geometry, group structure or distribution, respectively.

## 3. Top five unextracted mathematical targets

Rank combines scope, confidence in the interface and cost of formalization. “Unextracted” means the proposed formulation is absent from the audited public ledger. This audit cannot establish historical priority or exclude every equivalent internal lemma. Only §3.3 has a recorded Lean check. The other blocks specify targets, with local notation explained in prose. No new resolution of an open problem is certified here.

### 3.1. Multi-term Fermat–Catalan with moving exceptional primes

**P · PURE_MATHLIB_STRONG.** Fix n ≥ 2, put C = n choose 2 and fix real θ ≥ 0. Consider primitive signed integer tuples of length n+1 summing to zero with no nonempty proper zero subsum. Put H = max |xᵢ|. Suppose there exist positive integers pᵢ and positive aᵢ,bᵢ with |xᵢ| = aᵢ bᵢ^pᵢ. Require rad(∏aᵢ) ≤ H^θ and θ + Σ 1/pᵢ < 1/C. Then **only finitely many tuples x occur**, even with varying p, a and b. The bad primes may move and the multiplicities in a are unrestricted. With θ = 0 this gives the pure-power problem. The formulation counts values, avoiding infinite exponent choices for 1.

```lean
open Finset
-- H x = maximum absolute value, cast to ℝ
-- R a = positive radical of the product, cast to ℝ
theorem finite_power_values (n : ℕ) (hn : 2 ≤ n) (θ : ℝ) (hθ : 0 ≤ θ) :
    {x : Fin (n+1) → ℤ | univ.gcd x = 1 ∧ (∑ i, x i) = 0 ∧
      (∀ I : Finset (Fin (n+1)), I.Nonempty → I ≠ univ → ∑ i ∈ I, x i ≠ 0) ∧
      ∃ a b p : Fin (n+1) → ℕ,
        (∀ i, 0 < a i ∧ 0 < b i ∧ 0 < p i ∧ (x i).natAbs = a i * b i ^ p i) ∧
        R a ≤ H x ^ θ ∧ θ + (∑ i, (1 : ℝ) / p i) < 1 / (n.choose 2 : ℝ)}.Finite
```

**Dependencies.** `Theorems.abc_many_terms` (Statements.lean:200–204, T/AbcManyTerms.lean:2,27, Check.lean:76), N/Corollaries/ManyTermAbc/Main.lean:105–121 and Enlarge.lean:3. Compare `fermat_catalan` (Statements.lean:261) and `fermat_surface_finite` (:389). The latter has a different scope and can beat the equal-exponent threshold here.

**Deduction.** For fixed length, every nonempty set of sums of positive unit fractions has a maximum. Otherwise take a strictly increasing sequence. Successively pass to infinite subsequences on which each natural denominator is nondecreasing, using the well-order of ℕ, once per coordinate. The sums are now nonincreasing, a contradiction. Thus the allowed total including θ has a maximum σ strictly below 1/C, or the problem is empty. Choose ε > 0 with (C+ε)σ < 1. Every prime of ∏xᵢ divides ∏aᵢ or a base bᵢ, so rad(∏xᵢ) ≤ R(a)∏bᵢ ≤ H^σ. Apply the integer theorem at the maximum coordinate to get H^(1−(C+ε)σ) ≤ max(1,K). A bounded integer box is finite. This proof does not need pairwise coprimality.

**Stage-1 kill gate.** Prove the uniform gap independently for arbitrary fixed length using a monotone subsequence or the well-quasi-order on finite products of ℕ. Reject any argument choosing ε after the tuple. At n=2, θ=0, the family (2,3,r) must first qualify at r=7. At equality (3,3,3) the absorption step must fail. With four terms the equal-power test requires p>12. This leaves most of Lander–Parkin–Selfridge outside the argument.

### 3.2. A uniform algebraic obstruction for six distance constraints

**P target · F input (CUSTOM_DEF_FAITHFUL) · geometric bridge open.** There should be an absolute D such that for any six distinct real plane anchors, the first three noncollinear, all points at rational distances from the six lie on a nonzero real polynomial of degree ≤ D. A dense rational-distance set would supply such anchors and be contained in that zero set. No algebraicity of the anchors is assumed.

```lean
open MvPolynomial
theorem six_anchor_obstruction :
    ∃ D : ℕ, ∀ a : Fin 6 → Fin 2 → ℝ, Function.Injective a →
      LinearIndependent ℝ ![a 1 - a 0, a 2 - a 0] →
      ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
        ∀ x : Fin 2 → ℝ, (∀ i, ∃ q : ℚ,
          (x 0 - a i 0)^2 + (x 1 - a i 1)^2 = (q : ℝ)^2) → eval x P = 0
```

**Dependencies.** T/UniformBombieriLang.lean:1,30 (`bombieri_lang_uniform`, Statements.lean:1959) explains the specialization. Use the stronger N/GeneralType/UniformBounds/Points.lean:71–81 directly, with Cover.lean:51, D/Variety/Affine.lean:27,35 and D/Variety/GeneralType.lean:31,60,73. T/BombieriLang.lean:29 (Statements.lean:1877) alone requires a projective model over a number field. The anchors need not provide one.

**Construction.** Subtract the first squared-distance equation from the next two. Inverting the fixed 2×2 matrix writes each coordinate as a fixed constant plus two fixed multiples of rational differences. The union of the two coordinate ranges and ℚ lies in a space spanned by at most seven elements over ℚ. The extra coordinate t equal to the product of the six distances is rational. Enlarge scalars to the k₀ of §2 L3. In ℂ³ use the single degree-12 equation
\[
 t^2=F(x,y)=\prod_{i=1}^6 ((x-a_{i0})^2+(y-a_{i1})^2).
\]
In coordinates z=x+iy, w=x−iy this factors as f(z)h(w) with six distinct roots in each variable. A simple vertical divisor proves nonsquareness. The critical obligation is to construct the required generic point and general-type witness. A proposed proof compactifies over ℙ¹×ℙ¹ with branch bidegree (6,6). The formal canonical calculation gives (−2,−2)+(3,3)=(1,1). At each crossing the local equation is t²=uv up to a unit. Verify that dz∧dw/t and its multiples by z,w extend on a resolution, including the infinity charts, then justify regularity for *every* divisorial valuation in the repository predicate. The calculation alone does not furnish this Lean instance.

With g=12 the internal result would give a polynomial of degree B ≤ ack 9 14 nonzero modulo the equation. Reduce to A+tC. Each pair of t factors costs degree 12, so deg A ≤ 6B and deg C ≤ 6(B−1) when C ≠ 0. The norm A²−FC² is nonzero by nonsquareness and has degree ≤12B. Take a nonzero real or imaginary coefficient part. A real polynomial vanishing on a dense set vanishes everywhere by continuity and hence is zero.

**Stage-1 kill gate.** Build `DominatesGeneralType` for this one double cover, starting with a valuation over a crossing and another over infinity. A pole in the proposed forms kills this certificate. An equation merely vanishing on the whole cover gives zero norm and fails the test. Collinear anchors invalidate the coordinate inversion. Do not substitute `bombieri_lang_uniform_count` (Statements.lean:2000), which asks for a stronger hereditary property.

### 3.3. Sparse intersection of an additively small set and a multiplicatively small set

**P output · F quantitative input.** For fixed n and field degree d, above a common threshold N, suppose the intersection and the nonempty test sets B,C have at most N elements, Y and C exclude zero, and |X+B| ≤ L|B|, |YC| ≤ L|C| with L>0. Then |X∩Y| < L N^(1/(n+1)). There is no separate size cap on X or Y. The existential threshold hides the custom tower from the proposition.

**Dependencies.** `Theorems.erdos_szemeredi_three_sets` (Statements.lean:468, T/SumProduct.lean:2,56), N/Corollaries/SumProduct/Explicit.lean:1 and FewUnits.lean:4. Apply the dichotomy to A=X∩Y. In either branch inclusion bounds the larger set, and positivity cancels its test-set cardinality.

**Stage-1 kill gate passed in the saved run.** The following pilot elaborated and printed only `propext`, `Classical.choice`, `Quot.sound` (s1_extracted_notes.txt:488–493). Empty intersection is handled separately. Allowing C={0} breaks the multiplicative cancellation argument.

```lean
import Theorems.SumProduct
open Finset Module Growth
open scoped Pointwise

theorem sparse_overlap (n d : ℕ) :
    ∃ T : ℕ, ∀ {K : Type} [Field K] [NumberField K] [DecidableEq K],
    finrank ℚ K = d → ∀ (X Y B C : Finset K) (N : ℕ) (L : ℝ),
    T ≤ N → #(X ∩ Y) ≤ N → #B ≤ N → #C ≤ N →
    B.Nonempty → C.Nonempty → 0 ∉ Y → 0 ∉ C → 0 < L →
    (#(X + B) : ℝ) ≤ L * #B → (#(Y * C) : ℝ) ≤ L * #C →
    (#(X ∩ Y) : ℝ) < L * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
  refine ⟨tower 9 (700 * (n + 1) + d), ?_⟩
  intro K _ _ _ hd X Y B C N L large ha hb hc b c y z pos add mul
  subst d
  have hn : (0 : ℝ) < N := by exact_mod_cast b.card_pos.trans_le hb
  by_cases a : (X ∩ Y).Nonempty
  · have aux (Z : Finset K) (h : Z.Nonempty)
        (lt : (#(X ∩ Y) * #Z : ℝ) * (N : ℝ) ^ (-(1 / (n + 1)) : ℝ) < L * #Z) :
        (#(X ∩ Y) : ℝ) < L * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
      rw [mul_right_comm, Real.rpow_neg hn.le, ← div_eq_mul_inv] at lt
      exact (div_lt_iff₀ (Real.rpow_pos_of_pos hn _)).mp
        (lt_of_mul_lt_mul_right lt (by positivity))
    rcases Theorems.erdos_szemeredi_three_sets n a b c
        (fun h => y (mem_inter.mp h).2) z ha hb hc large with h | h
    · exact aux B b (h.trans_le ((Nat.cast_le.mpr
        (card_le_card (add_subset_add inter_subset_left (Subset.refl B)))).trans add))
    · exact aux C c (h.trans_le ((Nat.cast_le.mpr
        (card_le_card (mul_subset_mul inter_subset_right (Subset.refl C)))).trans mul))
  · rw [not_nonempty_iff_eq_empty.mp a, card_empty, Nat.cast_zero]
    positivity

#print axioms sparse_overlap
```

### 3.4. Decidable simultaneous polynomial hitting for integer affine dynamics

**P · PURE_MATHLIB_STRONG target.** For a single integer affine map in any fixed finite dimension, decide whether its forward orbit ever hits the common zero set of a finite input list of integer polynomials. Encode each polynomial as a list of coefficient and exponent-vector pairs. Encode the matrix, offset and initial vector as integer lists in row-major order, padding missing entries by zero. This avoids assuming a computability instance for abstract polynomials.

```lean
abbrev HitData := List ℤ × List ℤ × List ℤ × List (List (ℤ × List ℕ))
-- step d u x = A x + b, start d u = v, value d p x sums the monomials
theorem affine_hits (d : ℕ) :
    ComputablePred (fun u : HitData => ∃ n : ℕ,
      ∀ p ∈ u.2.2.2, value d p ((step d u)^[n] (start d u)) = 0)
```

**Dependencies.** `skolem_decidable` (Statements.lean:971, T/Skolem.lean:1,24), `skolem_mahler_lech` (:990, T/Skolem.lean:57), N/Corollaries/PowerSum/Recurrence/Zeros.lean:3 and LargeIndex.lean:3. The public zero test is the needed input. Positivity at Statements.lean:1079 imposes unrelated promises.

**Proof.** Replace the equations by the sum of their squares Q. Over ℤ its vanishing is equivalent to simultaneous vanishing, including the empty list. Pullback by an affine map preserves the module of monomials of total degree ≤ deg Q. Construct the finite integer matrix for that action. Cayley–Hamilton supplies a recurrence for Q evaluated along the orbit. Compute the first terms and the signed reversed coefficients in the convention of :971. Compose this list transformation with the zero decision procedure. The zero-set structure at :990 also transfers. The real work is a computable uniform transformation for unbounded input degree.

**Stage-1 kill gate.** For x↦x+1 starting at 0, the equation x−3=0 must yield a hit at 3. Adding x−4=0 must give none. Test the singular map x↦0 starting at 1 for a hit at 1. Failure on the latter exposes an illicit invertibility assumption. General polynomial iteration raises degrees and invalidates the finite matrix argument.

### 3.5. A moving-prime Thue–Mahler height bound for split forms

**P target and main input · F optional explicit input.** Let a,b,c be pairwise nonproportional primitive integer linear forms in two variables. For coprime integers u,v with all three evaluations nonzero, write H=max(|u|,|v|) and R=rad(|a(u,v)b(u,v)c(u,v)|). For each ε>0 there is K depending only on the forms and ε with H ≤ K R^(1+ε). In particular if the product is supported on a moving finite prime set S with ∏S ≤ H^θ for fixed θ<1, only finitely many such pairs occur. Any integral split form containing these three factors inherits the support test when its value is nonzero.

```lean
-- For l : ℤ × ℤ put ev l u v = l.1*u + l.2*v and det l m = l.1*m.2-l.2*m.1
theorem split_support (a b c : ℤ × ℤ)
    (h : det a b * det b c * det c a ≠ 0) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, ∀ u v : ℤ, IsCoprime u v →
      let t := ev a u v * ev b u v * ev c u v
      t ≠ 0 → (max u.natAbs v.natAbs : ℝ) ≤
        K * ((t.natAbs.primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)
```

**Dependencies.** `abc_int` (Statements.lean:90–93, T/Abc.lean:1,66, N/Vojta/Abc/Rational.lean:1) suffices, even for nonprimitive forms. For a quantitative alternative use `abc_numberField_explicit` (Statements.lean:136, T/AbcNumberField.lean:3–4,60, N/Vojta/Abc/SlopeOne.lean:1) after converting the ratio and heights. Compare `unit_equation_finite` (:179), `thue` (:880) and `schmidt_subspace_effective` (:936). The existential K above is not an implemented algorithm.

**Proof.** The terms A=det(b,c)a(u,v), B=det(c,a)b(u,v), C=det(a,b)c(u,v) sum to zero. The common gcd of A,B divides Δ=|det(a,b)det(b,c)det(c,a)| by applying the adjugate to recover Δu, Δv and using coprimality. Divide through, apply signed abc, and bound the new radical by rad(Δ)R. Invert the first two rows for H. To make K explicit, use the rational ratio −A/C, whose reduced numerator and denominator have maximum at least max(|A|,|C|)/Δ. Its exceptional primes divide Δt. Substitute n with 1/(n+1) ≤ ε in :136 and include the inverse matrix norm. For the moving-support consequence choose ε with θ(1+ε)<1 and absorb.

**Stage-1 kill gate.** Prove the gcd divisibility for the scaled rows before normalizing. For a=u, b=u+2v, c=u−2v and (u,v)=(2,3), common factors really occur. Dropping primitivity allows arbitrary multiples supported on one additional prime. An irreducible form needs a splitting-field argument with local denominator control. No general Baker estimate follows.

### Cross-checks against the seven requested problem families

| Proposed transfer | What the signature actually permits |
|---|---|
| Erdős–Ulam | §3.2 isolates the general-type certificate. Neither the fixed-field theorem (:1877) nor dominance alone supplies it. |
| Primitive roots, zero-free regions, class numbers, primality | `artin_holomorphy_riemannHypothesis` (Statements.lean:667) regularizes an L-function. Hooley's route needs uniform splitting counts over varying Kummer fields and a large-index tail. A single power witness at N/Period/SplitPrimes/FrobeniusDensity.lean:86–94 cannot supply them. The real-zero exclusion follows from :606 and the previous audit already located that example (s1_extracted_notes.txt:238–239). Class numbers need quantitative L-values and a class-number formula, and primality needs a bounded witness and algorithm. The torsion estimate :718 is a different observable. |
| Morton–Silverman and dynamical Mordell–Lang | Statements.lean:1190–1261 concerns maps of sets. The group hypothesis in :2581 supplies no multiplication law for arbitrary polynomial orbits. §3.4 extracts the degree-preserving case. No uniform preperiodic count follows from this reduction. |
| Baker, irrationality, S-units | `roth_effective` and `ridout_effective` (:830,856) constrain algebraic approximation. A variable linear combination of logarithms needs its own lower bound. §3.5 uses algebraic ratios where the prime support is visible. |
| Sums of powers | §3.1 absorbs a strict reciprocal gap. `abc_many_terms` (:200) gives no contradiction at the critical exponent or for a vanishing proper subsum. |
| Unlikely intersections and surfaces | `andre_oort` and `zilber_pink_not_dense` (:2968,2956) need a product dictionary for equations, special loci and dimensions on Y(1)^n beyond :3587. All geometric torsion need not be finitely generated (:2387). The fixed-genus, fixed-degree curve uniformity target is already :1285. A cuboid surface needs a model, proof of dominance and elimination of points on the residual curves. Non-density alone would allow isolated solutions. Arithmetic BMY (:1697) supplies no such elimination. |
| Higher moments and automata | §3.3 bounds support overlap. Cardinality lower bounds alone leave representation multiplicities uncontrolled, so one cannot read off upper bounds for high moments. §3.4 applies to repeated action of one matrix, with no quantification over arbitrary words in different matrices (:971,990). |

## 4. Eight intermediate lemmas worth exporting

These declarations already occur in the source. Export means exposing the existing hypotheses and conclusion through a stable entry point. The proposed uses below require separate proofs.

| Declaration and source | Standalone use and boundary |
|---|---|
| `mul_relVal_le_submodularGap`, `src/New/Foundations/Filtration/QuotientVolume.lean:124` | Quantify the cost of a relative displacement in a complete metric lattice. Reuse the gap estimate in stability arguments where only an order and a valuation are available. |
| `fibre_harderNarasimhanFiltration_naturality`, `src/New/Foundations/Sections/HarderNarasimhan.lean:371` | Compare fibres under the stated morphism hypotheses. This is the compatibility to check before changing the representation of sections. |
| `HasFullNorm.fibre_hnFiltration_eq_digitPoint`, `src/New/Lift/FullNorm/Interpolation.lean:161` | Replace a geometric fibre by explicit weighted digits. Keep the full-norm certificate in the public API so the equality cannot be applied to an arbitrary interpolation table. |
| `logHeight_le_of_sum_eq_zero`, `src/New/Corollaries/ManyTermAbc/Main.lean:105–121` | Retain the valuation-disagreement sum before specialization to integers. Common local scaling cancels, making this useful for projective equations with overlapping support. |
| `exists_specializesToRat_rank_span_le`, `src/New/GeneralType/UniformBounds/Points.lean:60–69` | Package the rational specialization and rank budget together. This separates the cost of algebraic extension from the number of transcendental parameters. |
| `exists_hypersurface_of_dominatesGeneralType`, `src/New/GeneralType/UniformBounds/Points.lean:78–81` | A bounded-degree separator for coordinates in a low-rank span. Both ideal memberships are indispensable for taking norms in §3.2. |
| `exists_hypersurface`, `src/New/GeneralType/Heights/Projective.lean:228–235` | A single integer form for all allowed fields simultaneously, of size at most (D+2)^ack(9,g+d+1). Keep the chart, positive dimension and discriminant constraints. |
| `exists_isFrobenius_pow_mem_coset`, `src/New/Period/SplitPrimes/FrobeniusDensity.lean:86–94` | Construct a small avoiding prime compatible with integral generators. Useful for finite-quotient separation when a power suffices. The bound is τ(s+20) under the stated size and inertia budgets. |

## 5. Verdict and first Lean proof

**Formalize `finite_power_values` first.** It gives one pure integer statement for varying exponents, signs, overlapping supports and moving exceptional primes. Its proof needs no geometric dictionary. The decisive quantifier is a single ε before all tuples in `Theorems.abc_many_terms` (T/AbcManyTerms.lean:27, Statements.lean:200–204).

Start with the finite-product monotone subsequence lemma. Use it to bound the reciprocal sums strictly away from the cutoff, then prove the prime-support inclusion in ℕ and transfer it to the signed radical. Finish by absorbing the height power and embedding the solution set in a finite box. Check the specialization θ=0, n=2 against `fermat_catalan` (Statements.lean:261), including the powered-value convention, and run `#print axioms finite_power_values`. A result with fixed exponents or a tuple-dependent constant would miss the target.

The checked overlap proof is ready as a smaller companion. The six-anchor result has higher geometric upside but depends on the unresolved valuation certificate. The ledger, import graph and pilot record the earlier run. This report adds deductions and proof plans, with no fresh full-repository build.

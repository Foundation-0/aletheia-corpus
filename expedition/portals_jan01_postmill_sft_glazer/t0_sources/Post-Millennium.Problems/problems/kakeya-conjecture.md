# Kakeya Conjecture

## Statement

Every Besicovitch (Kakeya) set in $\mathbb{R}^n$—a compact set containing a unit line segment in every direction—has Hausdorff dimension $n$.

## Why It Matters

Solved in $\mathbb{R}^2$ (Davies) and solved in $\mathbb{R}^3$ by Hong Wang and Joshua Zahl (February 2025); open for $n \ge 4$.

## Current State

**Statement formalised** (`IsKakeyaSet`, `KakeyaConjecture` using Mathlib's `dimH` from `Mathlib.Topology.MetricSpace.HausdorffDimension`, plus `kakeya_one_contains_unit_interval`, `kakeya_conjecture_one`, `dimH_kakeya_le`, `one_le_dimH_kakeya`, and `kakeya_dimH_bounds` ($1 \le \dim_H K \le n$ for $n \ge 1$), `sorry`-free). In [`MinkowskiKakeya.lean`](../PostMillenniumProblems/Analysis/MinkowskiKakeya.lean), `lowerMinkowskiDim` is defined via bounded ball exhaustion and `lowerMinkowskiDim_le_two`, `lowerMinkowskiDim_ge_two_of_log_bound`, and `lowerMinkowskiDim_eq_two_of_log_bound` are proved (`sorry`-free), reducing $\dim_M K = 2$ for planar Kakeya sets to the logarithmic thickening bound `volume (Metric.thickening δ K) ≥ c / log (1 / δ)`. Note that this is a box-counting (Minkowski) dimension statement rather than a Hausdorff dimension statement: since $\dim_H \le \dim_M$ (and a compact set with $\dim_H = 0$ can satisfy the log thickening bound), $\dim_M K = 2$ does not imply `KakeyaConjecture 2`. In [`CordobaTube.lean`](../PostMillenniumProblems/Analysis/CordobaTube.lean), Córdoba's planar $L^2$ tube argument is formalised (`volume_two_slab_eq`, `volume_thickening_seg_ge`, `volume_thickening_seg_le`, `integral_sq_sum_indicators`, `l2_tube_bound_of_hypotheses`, `gridDir_unit`, `gridDir_det_ne_zero`, `gridDir_ang_sum`, `kakeya_thickening_log_bound`, and `kakeya_lowerMinkowskiDim_eq_two`, `sorry`-free), proving $\dim_M K = 2$ for planar Kakeya sets. Besicovitch's measure-zero construction and the planar Hausdorff case ($n = 2$, proved by Davies 1971) remain to be formalised.

## What Would Have to Be True to Finish

Formalisation of the planar/Besicovitch results, plus a refereed proof for $n \ge 4$.

## Lean File

[`PostMillenniumProblems/Analysis/Kakeya.lean`](../PostMillenniumProblems/Analysis/Kakeya.lean)

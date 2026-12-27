# Closed nearest-neighbour shells

Run `python3 -I -B certified_knn_oracle.py` here to print the deterministic JSON report. Run `python3 -I -B ../run_r4.py` to check three interpreter modes and regenerate the stored results. The oracle uses synthetic data, Python's standard library and no Meridian code.

## What the oracle checks

For a query q, the closed kth shell contains every candidate at distance at most the kth distance, including all boundary ties. A fixed-length list can omit ties. The translation tests compare the whole shell for each query and report the fraction of identical shells. All 1,152 query and offset combinations agree.

For a partition cell with centre c and radius r, every distance is at least max(0, ‖q−c‖−r). Before using the bound the oracle checks the ID cover, disjointness and radii. Let R be the kth smallest upper distance among distinct retained candidates. The true kth distance cannot exceed R. The cell can be discarded when its lower distance exceeds R. Equality can lose a tied point.

| Experiment | Queries | Strict failures | Exact non-strict failures |
|---|---:|---:|---:|
| Exhaustive integer probe | 10,890 | 0 | 108 |
| Random partitions | 750 | 0 | 9 |
| Balls aligned with the boundary | 450 | 0 | 367 |

The exact and outward-rounded searches each skipped 19,430 of 61,200 candidate incidences in the multidimensional tests, counting the aligned cases once. The exact non-strict rule lost 1,101 shell members. Outward rounding can hide an equality in a particular run. The strict predicate is what guarantees exclusion.

## Arithmetic and limits

The oracle assumes ordinary binary64 operations with gradual underflow, correctly rounded square roots and adjacent representable bounds from `math.nextafter`. It computes ambiguous squared distances as rational numbers on the stored coordinates. At 10¹² the chosen 2⁻¹² grid remains representable. Translating two coordinates separated by 2⁻³⁰ to the same offset can erase the difference before search starts.

The expanded-norm baseline rounds scalar operations explicitly. Its recall need not match a particular matrix library. These tests establish no guarantee for incomplete search, device kernels or pre-rounded input data. The same program also checks distinct optimal Gram matrices for a regular tetrahedron and the two-cell sampling bias by exact enumeration.

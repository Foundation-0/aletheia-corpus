# QldpcHolonomy README Precision Fix Receipt

Only deliverable/README.md and deliverable/SHA256SUMS were touched.
1. Added D > 0 to cross_linked_obstruction and w > 0 to pullback_gap and odd_order_gap.
2. Added `Separated a b` to the twin_two_iff equivalence.
3. Stated that the crosstalk obstruction concerns pulled-back schedules and parallel base edges with different voltages.
4. Added the distinct-products hypothesis to Li et al.'s unrestricted depth-7 theorem and scoped `bravyi_optimal` to label schedules of the 1×1 two-block construction.
5. Credited Nguyen et al. + Li et al. for the universal label-depth formula m + n + (m*n mod 2), described `universal_depth` as certifying both directions in one `Init`-only Lean framework, and noted that `Commutes` needs `Proper` for circuit interpretation while `Schedulable` and `LiftSchedulable` enforce collision freedom and parity.

apros gate (--dupes --strict): 0 failure(s), 0 warning(s).
Leak scan across all 29 tracked files (excluding .lake/): 0 hits.
Old README.md SHA-256: d5a19577bdc25f593a8456f5ed4e946d22c6915b6cd3f97b2ce6b56d06cdfd84
New README.md SHA-256: c2bd0b617100e24b6eebf582f23797ca2f0141f2c6b7ee61bfa4af7466ac6b84
Manifest diff: only README.md changed digest; 28/28 other files byte-identical.
sha256sum -c SHA256SUMS: 29/29 OK, 0 strays.
New SHA256SUMS SHA-256: c95c1babd7b141626cabf71d47b6fa490c9a787305a9f296108972148bbc8d41

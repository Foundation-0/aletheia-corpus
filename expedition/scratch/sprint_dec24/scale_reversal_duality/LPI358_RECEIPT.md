# LPI-358 · Round 1 receipt

- [Exploration and replay](SCALE_REVERSAL_DUALITY_EXPLORATION.md) · SHA-256 `d29211930bd0fcc4ceb36d78269e182fe359af66aa4916b12472b475d3704238`
- [Exact verifier](verify_scale_reversal_duality.py) · SHA-256 `636412c31d7dbacd3e604c488a9a85d25dc58e44ed1698784142d303283f96dc`
- [Lean source](ScaleReversalDuality.lean) · SHA-256 `0c647384b8ad56998eb65fe6a575aaebff399d85fbbbb6b8a509c261dd9fe699`
- Python 3.14.8 · `-I -B`, `-I -O -B`, `-I -B -W error` all exit 0, empty stderr, identical 4536 bytes. Combined `-I -O -B -W error` also matches.
- Complete stdout SHA-256 `56566188012e97a03223f5890304ebeebba1780bc83ec57ad5e25ed8e3567ca1`
- Inner certificates SHA-256 `478e3fd9393902a646a723ec2fe86b4ef57402d109d306e182b1cdabccb579ad`
- 882 executed Boolean checks, no bare assertions or floating-point arithmetic. All 23 selected formula mutations rejected in both modes tested.
- Lean 4.33.1 · clean build in `/tmp` with warnings fatal. Read-only dependencies from `repos/math0/lean`. No project module imported.
- 40 named theorems comprise 10 on roots and windows, 9 on reversals and risk, 21 on Hermitian forms, detector bounds and pinching.
- Zero placeholders or new axioms. All 40 axiom lists contain only `propext`, `Classical.choice`, `Quot.sound`.
- Axiom log SHA-256 `b554bcd8916767cbf6a8a9573db5fc0fdfe55a7e9ec9ff47d157dc0be35cce52`

## Findings

- Three powers reduce exactly to a two-cost sublevel test. Exponential and Padé models need endpoint checks. Two force reversals alone cannot certify binding.
- Strict sharpness uses Φ < 1. At critical separation the two boundaries merge. A dyadic grid can miss a feasible continuous window.
- For the rational shear in the infinity norm, the peak is 16/9 at step 2 and the Kreiss constant is 4/3.
- At step widths above 2 code collisions begin. The best decoder beats the baseline until 16/5 in the same example.
- Sampling aliases frequencies. Pinching erases coherence. The Stage-2B bridge preserves a PSD constraint. Fixed-field attraction needs a separate dynamical argument.
- Physical estimates are illustrative. The archived native Dory depth trace violates a single-minimum law. Priority remains N0 with local N1 candidates.

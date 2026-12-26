# Honest Verification Boundaries & Limitations — `Behrend4cTorus`

- Erdős Problem #142 remains OPEN; this package improves the explicit constant C_4c in the Behrend-Elkin-Green-Wolf-Deldor14 3-AP lower bound rather than altering the sqrt(log N) order.
- Lean proves carry exclusion, concave geometry, and the exact rational ln(1/lam) -> C_4c transfer (with ZERO Classical.choice), while the 49,152-node discrete operator inequalities are verified with zero floats by `scripts/verify_behrend4c_record.py --controls`.
- Breaking C_4c < 2.50 via coupled higher-dimensional reflected operators, beating 2.505 directly for k=4, and closing 2D/3D torus (19,18,18) / M(7,3) remain open frontiers.
- Preprint status: not peer reviewed.

## AI-Assistance Disclosure
AI-assisted mathematical exploration, Lean 4 proof engineering, and AMS-LaTeX typesetting were performed under the direction and verification oversight of the author (Alexander Stephen Donahue). All formal theorems are independently machine-checked by Lean 4.35.0, fresh-kernel `leanchecker`, Rust kernel `nanoda_bin`, and independent non-Lean oracles.

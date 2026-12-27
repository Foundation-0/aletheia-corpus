# FINDINGS: HASM equilibrium geometry (2026-12-26)
**Status:** ALL PASS. 28 exact, 23 symbolic, 5 float witnesses, 12 negative controls. No physical test; stresses in design tables are assumed.
**R4 stdout SHA-256 (normal = -O = -W error):** `04f405173dd5b85a6c9d7d45727cdb54110f2b67ebe5b5b25f8469e7ecdb2805`

**Proved (linear elasticity)**
1. Flat wall, parabolic stress: `δ* = d0 cos(kx)/cos(kL/2)`, `k² = 6σ/(E'H²)`, lands flat in one pass. A uniform cut misses by `k²d0L²/8`.
2. Recutting gives partial sums of `sec(kL/2)` and converges iff `kL < π`. At `kL = π` no cut works; that stress is exactly 2× Euler buckling.
3. Sphere, uniform cut: `h* = [(T+Λ)+√((T+Λ)²-4ΛH)]/2`; nothing below `T_min = 2√(ΛH)-Λ` is reachable.
4. Sphere, all harmonics: `η_l* = T_l/(1-Π/Π_l)`, `Π = σR/(Eh)`, thin limit `Π_crit = 2/[(1-ν)+√(2(1-ν)(2+ν))]`.
   Exact 3D elasticity agrees within 0.6 h/R in 16 cases.
5. Stress known to fraction u: gain over the naive cut is `(1-P)/u`, P = Π/Π_l. Compensation helps iff `u < 1-P`.
6. Curvature: K > 0 is governed by the smaller principal curvature; K ≤ 0 loses size-free protection (local analysis).
7. t-designs with t ≥ 2: `I = (2/3)MR² I₃` and zero gyroscopic torque. Icosahedron and dodecahedron are silent in harmonics 1..5.
8. Golden-angle spiral: mean z² = 1/3 - 1/(3N²), so it is never a 2-design.
9. Cusp/length frontier: `L_min = πρ√[(2ρ+ε)(2ρ+2Rc+ε)/(ε(2Rc-ε))]`, attained exactly when the half-pitch is π/n.
10. Golden-angle covering: bulk worst case π/2 with no O(1/√i) term; the pole is worse, 1.8606 (float).

**F10 fix:** π/2 was right; the check wrongly counted acute triangles that contain another point. It now tests for empty caps and finds all
2N-4 (Euler). Result 1.5715 against 1.5708, tolerance unchanged. The old filter (1.6168) is kept as a rejected control.
**Falsifiers rejected:** cubic stress profile, supercritical loop (kL = 4), unreachable target, buckling value used as Π_crit, solve at Π_l,
missing or misplaced mass, equatorial ring (balance and gyro torque), spiral as a 5-design, acute-triangle filter. 9/9 code mutations were caught (separate run).
**Limits:** no literature search, so no novelty claim; no plasticity, cutting-induced stress or clamping; frontier proved for spheres only.
**Files:** verify_hasm_equilibrium_geometry.py, HASM_THEOREMS_AND_DESIGN.md (includes the SOP-27 peel), FINDINGS.md, r4_{normal,optimized,warnings}.out,
SHA256SUMS. `_vendor/` (SymPy 1.14.0) is needed to run if SymPy is not installed; it is not covered by SHA256SUMS.

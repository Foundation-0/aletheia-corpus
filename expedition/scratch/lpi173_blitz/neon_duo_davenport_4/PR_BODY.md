## Summary

This pull request adds `studies/davenport-support4-and-3d-box-spectrum/`, establishing three linked exact theorems extending the centered rectangular 3-support Davenport theorem (`#208`) both to higher support in $\mathbb{Z}^2$ and to centered three-dimensional integer boxes in $\mathbb{Z}^3$:

1. **Exact 2D Support-4 Rectangular Davenport Constant (`DavenportSupport4And3DBox.lean`, `exact_davenport_four_support_rect`):**
   For every centered integer rectangle $R = ([-m, m] \times [-n, n]) \cap \mathbb{Z}^2 \setminus \{(0,0)\}$ with $2 \le m \le n$,
   $$D^{(4)}(R) = D^{(3)}(R) - 1 = 4mn - \delta(m, n) - 1.$$
   The upper bound pairs a universal 2D-cone Hilbert-basis pigeonhole lemma (`int_cone_pigeonhole`: every coprime interior generator $d a = u r_1 + v r_2$ satisfies $u + v \le d$) with corner-edge rigidity (`two_cornerEdgePerm_sharing_two_ne_length`), while unconditional pair-contraction (`minZeroSum4_2d_exists_of_test`) achieves $D^{(3)}(R) - 1$ for every rectangle.

2. **3D Box First-Order Volume-Collapse Ceiling, Exact Attainment Criterion, Cube Obstruction, & Sharp Families (`Box3DDavenportSpectrum.lean`):**
   For every centered 3D box $B = ([-m_1, m_1] \times [-m_2, m_2] \times [-m_3, m_3]) \cap \mathbb{Z}^3 \setminus \{0\}$ with $2 \le m_1 \le m_2 \le m_3$, column-gcd resonance collapses the naive inscribed-tetrahedron bound $16 m_1 m_2 m_3$ by a first-order surface-area term to
   $$D^{(4)}(B) \le C_3(m_1, m_2, m_3) := 8 m_1 m_2 m_3 + (2m_1 - 1)(2m_2 - 1)(2m_3 - 1)$$
   across all ranks 1, 2, and 3 (`box3d_davenport4_le_ceiling`), with exact if-and-only-if attainment (`box3d_davenport4_ceiling_iff`):
   $$D^{(4)}(B) = C_3(m_1, m_2, m_3) \iff \gcd(4m_2 m_3 - 2m_3 + 1,\; 4m_3 m_1 - 2m_1 + 1) = 1 \;\lor\; \gcd(4m_2 m_3 - 2m_2 + 1,\; 4m_1 m_2 - 2m_1 + 1) = 1.$$
   As immediate corollaries:
   - **3D Cube Obstruction (`cube3d_never_attains_ceiling`):** No cube $[-m, m]^3$ ($m \ge 2$) ever achieves $C_3(m, m, m)$, because $4m^2 - 2m + 1 \ge 13$ divides all four determinants of both chiral families (concretely $D^{(4)}([-2,2]^3) = 79 < 91$).
   - **Three Infinite Sharp Families (`box3d_sharp_consecutive_families`):** For every $m \ge 2$, $(m, m, m+1)$, $(m, m+1, m+1)$, and $(m, m+1, m+2)$ all attain $C_3$ via explicit closed-form polynomial Bézout identities.

3. **3D Support-5 Rank-3 Wall Collapse & Triple-Contraction Witness (`Box3DSupport5Collapse.lean`):**
   Chiral 2-vertex intersection rigidity (`two_chiral_sharing_two_eq`: any two distinct chiral ceiling tetrahedra share at most one vertex) combines with `int_cone_pigeonhole` to prove that every minimal rank-3 support-5 zero-sum sequence in $B$ satisfies $L \le C_3(m_1, m_2, m_3) - 1$ (`box3d_rank3_support5_lt_ceiling`). Whereas all six pairwise sums of a chiral ceiling tetrahedron exit $B$, the unique triple sum $v_X + v_Y + v_Z = (m_1 - 1, -(m_2 - 1), m_3 - 1) \in B$ constructs an explicit minimal rank-3 support-5 sequence of length $C_3(m_1, m_2, m_3) - 2$ whenever `Box3DAttainsCeiling` holds (`box3d_rank3_support5_exists_ceiling_sub_two`).

## Verification

- **Lean 4.36.0 (Pure-`Init`, zero Mathlib):** All three modules (`147` public theorems across `6,626` lines) compile cleanly with `-DwarningAsError=true` and pass both `leanchecker -v` and `leanchecker --fresh`. Every main theorem depends strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, custom axioms, `native_decide`, or `unsafe`.
- **Exact-integer Python oracle (`verify_davenport_support4_and_3d.py`):** AST-audited (`0` bare `assert`, `0` floats, `0` true-division `/`) and verified byte-identical across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (14,890 positive + 1,101 sharp-boundary 2D-cone tests, 4 exhaustive and 190 constructive 2D rectangles with 380 negative controls, all 286 3D boxes in $[2..12]^3$ with 44 negative controls, 49 cube obstructions, 87 sharp-family instances, 35 chiral intersection rigidity boxes, and 264 support-5 witnesses with 528 negative controls).
- **Site record validation & checksums:** `HEADLINER_ENTRY.json` passes `scripts/build_site.py:check_records` with zero errors; all study files verified via `sha256sum -c SHA256SUMS`.

All results are derived independently; worldwide publication priority remains unconfirmed.

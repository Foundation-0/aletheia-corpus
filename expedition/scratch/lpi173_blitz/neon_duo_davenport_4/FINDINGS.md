# Findings: Rectangular Support-4 Davenport, 3D Box Volume-Collapse Spectrum, and 3D Support-5 Rank-3 Wall Collapse

## 1. Exact Theorem Inventory (147 Public Lean 4.36.0 Theorems, Pure-`Init`)

### Module 1: `DavenportSupport4And3DBox.lean` (63 theorems, 2,670 lines)
- **`int_cone_pigeonhole`:** Universal 2D-cone Hilbert-basis pigeonhole lemma: for $d \ge 2$, $0 < u, v < d$, $\gcd(u, d) = \gcd(v, d) = 1$, $u + v > d$, there exists $k \in [2, d-1]$ with $0 < (ku) \bmod d < u$ and $0 < (kv) \bmod d < v$.
- **`two_cornerEdgePerm_sharing_two_ne_length`:** Corner-edge rigidity in centered rectangles $R = ([-m,m]\times[-n,n])\cap\mathbb{Z}^2\setminus\{0\}$ ($2 \le m \le n$): no two distinct 3-support circuits of length $> 4mn - 2m$ sharing two vectors can have equal length.
- **`exact_davenport_four_support_rect` (Main Theorem 1):** For all $2 \le m \le n$,
  $$D^{(4)}(R) = D^{(3)}(R) - 1 = 4mn - \delta(m, n) - 1.$$
- **`minZeroSum4_2d_le_4mn_sub_2`:** Symmetric upper bound $L \le 4mn - 2$ for all $m, n \ge 2$ (used to eliminate coplanar rank-2 sequences in 3D).

### Module 2: `Box3DDavenportSpectrum.lean` (39 theorems, 2,102 lines)
- **`vol6_shifted_bound_and_eq`:** Shifted-simplex volume-collapse bound and rigidity lock: any 4 vectors in $B = \prod_{k=1}^3 [-m_k, m_k] \cap \mathbb{Z}^3$ ($2 \le m_1 \le m_2 \le m_3$) with at least one interior coordinate ($|c| \le m_k - 1$) on each axis satisfy $|6 \operatorname{Vol}(T)| \le C_3(m_1, m_2, m_3) := 8 m_1 m_2 m_3 + (2m_1 - 1)(2m_2 - 1)(2m_3 - 1)$, with equality locking the 4 vertices into the 16 chiral tetrahedra (`IsChiralCeilSet`).
- **`chiral_plus_prim_iff` & `chiral_minus_prim_iff`:** Prime-free Bézout ideal equivalence collapsing $\gcd(D_C, D_X, D_Y, D_Z) = 1$ to $\gcd(4m_2 m_3 - 2m_3 + 1, 4m_3 m_1 - 2m_1 + 1) = 1$ (resp. $\gcd(4m_2 m_3 - 2m_2 + 1, 4m_1 m_2 - 2m_1 + 1) = 1$).
- **`box3d_davenport4_le_ceiling` (Main Theorem 2A):** Unconditional 3D support-4 ceiling $L \le C_3(m_1, m_2, m_3)$ across ALL ranks 1, 2, 3.
- **`box3d_davenport4_ceiling_iff` (Main Theorem 2B):** Exact if-and-only-if attainment criterion `MinZeroSum4_3D m1 m2 m3 (Ceiling3D m1 m2 m3) ↔ Box3DAttainsCeiling m1 m2 m3`.
- **`cube3d_never_attains_ceiling` (Corollary 2C):** Every 3D cube $[-m, m]^3$ ($m \ge 2$) is obstructed by $4m^2 - 2m + 1 \ge 13$, forcing $D^{(4)}([-m, m]^3) \le C_3(m, m, m) - 1$.
- **`box3d_sharp_consecutive_families` (Corollary 2D):** Every box $(m, m, m+1)$, $(m, m+1, m+1)$, and $(m, m+1, m+2)$ ($m \ge 2$) attains $C_3$ identically.

### Module 3: `Box3DSupport5Collapse.lean` (45 theorems, 1,854 lines)
- **`two_chiral_sharing_two_eq`:** Chiral 2-vertex intersection rigidity: any two distinct chiral ceiling tetrahedra in $B$ ($2 \le m_1 \le m_2 \le m_3$) share at most 1 vertex.
- **`box3d_rank3_support5_lt_ceiling` (Main Theorem 3A):** Every minimal rank-3 support-5 zero-sum sequence in $B$ ($2 \le m_1 \le m_2 \le m_3$) satisfies $L \le C_3(m_1, m_2, m_3) - 1$.
- **`box3d_rank3_support5_exists_ceiling_sub_two` (Main Theorem 3B):** Whenever `Box3DAttainsCeiling m1 m2 m3` holds, contracting the unique in-box triple sum $v_X + v_Y + v_Z = (m_1 - 1, -(m_2 - 1), m_3 - 1)$ yields a minimal rank-3 support-5 zero-sum sequence of length $C_3(m_1, m_2, m_3) - 2$.

## 2. Exact Computational Verification (`verify_davenport_support4_and_3d.py`)
- Passed byte-identically under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
- AST audit: `asserts=0`, `true_divs=0`, `float_consts=0`, `float_calls=0`.
- Empirical coverage:
  - **2D-Cone Pigeonhole:** 14,890 positive witnesses + 1,101 sharp-boundary ($u + v = d$) negative controls ($2 \le d \le 60$).
  - **2D Support-4:** Exhaustive verification on $(2,2), (2,3), (2,4), (3,3)$; constructive + independent exact kernel-minimality verification on all 190 rectangles $2 \le m \le n \le 20$ with 380 negative controls; 2D support-5 witness on $[-2,2]^2$ of length $10 < 12 < 13$.
  - **3D Support-4:** All 286 ordered boxes in $[2..12]^3$ (264 attaining with verified Bézout ideal witnesses + exact minimality, 11 obstructed cubes, 11 non-cubic obstructed boxes with 44 negative controls); 49 cube obstructions ($2 \le m \le 50$); exact $[-2,2]^3$ optimum witness of length $79 < 91$ (`v = [(1,1,2), (-2,-2,1), (-2,2,-2), (2,-1,-2)]`, `a = (26,18,15,20)`); 87 consecutive sharp-family instances ($2 \le m \le 30$).
  - **3D Support-5:** 35 chiral intersection rigidity boxes (`max_inter == 1` across all 16 chiral tetrahedra); verified all 6 chiral pairwise sums exit $B$ while $v_X + v_Y + v_Z$ is the unique in-box triple sum; verified exact Cramer-kernel minimality on all 264 attaining $C_3 - 2$ witnesses in $[2..12]^3$ plus 528 negative controls.

## 3. Open Escalation Frontiers
1. **2D Support $s \ge 5$:** 3D simplicial cone Hilbert-basis regime (Reeve/Sebő wall where $\lambda_1 + \lambda_2 + \lambda_3 \in (1, 2)$ can occur).
2. **Obstructed 3D Boxes:** Exact second-order drop $C_3 - D^{(4)}(B)$ for cubes $[-m, m]^3$ ($91 - 79 = 12$ at $m = 2$) and resonant non-cubic boxes (e.g. $(4, 4, 7)$, $(2, 8, 10)$).
3. **3D Rank-3 Support-5 Sharp Gap:** Whether any non-contraction configuration reaches $C_3 - 1$ on attaining boxes, or whether $D^{(5), \text{rank } 3}(B) = C_3 - 2$ universally.

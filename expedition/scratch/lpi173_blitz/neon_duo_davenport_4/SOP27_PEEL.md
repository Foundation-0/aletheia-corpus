# SOP-27 Why-Peel: Rectangular Support-4 Davenport, 3D Box Volume-Collapse Spectrum, and 3D Support-5 Rank-3 Wall Collapse

## Layer 0 — Starting Surface (`Foundation-0/math0#208`)
On centered integer rectangles $R = ([-m, m] \times [-n, n]) \cap \mathbb{Z}^2 \setminus \{(0,0)\}$ ($2 \le m \le n$), 3-support minimal zero-sum sequences have exact Davenport constant
$$D^{(3)}(R) = 4mn - \delta(m, n), \qquad \delta(m, n) = \min\{ij : i,j \ge 1,\; \gcd(i,m)=\gcd(j,n)=\gcd(2m-i, 2n-j)=1\}.$$
Because $\dim \ker(V) = 3 - 2 = 1$, every rank-2 3-support minimal zero-sum sequence is uniquely determined by the primitive Cramer determinant triple $(D_1, D_2, D_3) / g$, with $D_1 + D_2 + D_3 = 2 \operatorname{Area}(T)$.

## Layer 1 — Why 2D Support-4 Collapses Exactly to $D^{(4)}(R) = D^{(3)}(R) - 1$
1. **Kernel-Dimension Jump ($1 \to 2$) and Universal 2D-Cone Pigeonhole:**
   At support $s = 4$ in $\mathbb{Z}^2$, a rank-2 configuration has a 2D kernel cone $C = \ker_{\mathbb{R}}(V) \cap \mathbb{R}_{\ge 0}^4$ bounded by two primitive extreme rays $r_1, r_2$ (each of support $\le 3$). Every interior minimal zero-sum sequence $a$ satisfies $d a = u r_1 + v r_2$ with $d, u, v > 0$ and $\gcd(u, d) = \gcd(v, d) = 1$.
   - *Obstruction to $u + v > d$:* The modular subsets $A = \{k \in [0, d-1] : (ku) \bmod d \le u\}$ and $B = \{k \in [0, d-1] : (kv) \bmod d \le v\}$ have exact sizes $u + 1$ and $v + 1$ (by coprimality of $u, v$ to $d$). If $u + v > d$, then $|A \cap B| \ge (u + 1) + (v + 1) - d \ge 3$; discarding $k \in \{0, 1\}$ leaves $k \in [2, d-1]$ producing a strictly smaller nonzero integer kernel element $b = ((ku \bmod d) r_1 + (kv \bmod d) r_2)/d$ with $0 \le b < a$, contradicting minimality.
   - Hence $u + v \le d$ universally (`int_cone_pigeonhole`), forcing $\|a\|_1 \le \max(\|r_1\|_1, \|r_2\|_1) \le D^{(3)}(R)$.
2. **Strict Drop ($-1$) from Corner-Edge Rigidity:**
   Any two distinct 3-support circuits of length $> 4mn - 2m$ sharing two vectors cannot have equal length (`two_cornerEdgePerm_sharing_two_ne_length`). Since $r_1, r_2$ are supported on two distinct 3-element subsets of $\{v_1, v_2, v_3, v_4\}$ (which share 2 vectors), at least one satisfies $\|r_i\|_1 < D^{(3)}(R)$, forcing $\|a\|_1 \le D^{(3)}(R) - 1$.
3. **Unconditional Realization via Pair-Contraction:**
   For the optimal 3-support circuit $(v_1, v_2, v_3)$ with defect $(i, j)$ ($ij < 2m$), at least one pairwise sum lies strictly inside $R$:
   - $i \le m, j \le n \implies v_1 + v_2 = (-i, -j) \in R$;
   - $i > m \implies j = 1$ and $v_2 + v_3 = (2m - i, 0) \in R$;
   - $j > n \implies i = 1$ and $v_1 + v_3 = (0, 2n - j) \in R$.
   Replacing one copy of the summed pair by a single copy of their sum lowers the length by exactly $1$ while preserving minimality unconditionally (`exact_davenport_four_support_rect`).

## Layer 2 — Next-Level Escalation Wall in 2D ($s = 5$)
At support $s = 5$ in $\mathbb{Z}^2$, $\dim \ker(V) = 5 - 2 = 3$. In a 3D simplicial cone, the 2D pigeonhole sum bound $\lambda_1 + \lambda_2 \le 1$ fails (the Reeve/Sebő 3D Hilbert-basis wall allows primitive interior generators with $\lambda_1 + \lambda_2 + \lambda_3 \in (1, 2)$). Empirically on $[-2, 2]^2$, $D^{(3)} = 13$, $D^{(4)} = 12$, and $D^{(5)} = 10$ (witness `(((-2,-1),(-2,0),(0,1),(1,-2),(2,2)), (3,1,1,2,3))`).

## Layer 3 — Why 3D Box Support-4 Suffers a First-Order Surface-Area Collapse
On centered 3D boxes $B = ([-m_1, m_1] \times [-m_2, m_2] \times [-m_3, m_3]) \cap \mathbb{Z}^3 \setminus \{0\}$ ($2 \le m_1 \le m_2 \le m_3$):
1. **Column-GCD Resonance Kills the Inscribed Regular Tetrahedron:**
   The maximum volume of a tetrahedron in $B$ is $6 \operatorname{Vol}(T) = 16 m_1 m_2 m_3$ (attained on 4 alternating box corners). However, if all 4 vertices lie on $|x| = m_1$ (or $|y| = m_2$, or $|z| = m_3$), then $m_k$ divides every $3 \times 3$ Cramer determinant, forcing $g = \gcd(D_1, D_2, D_3, D_4) \ge m_k \ge 2$ and collapsing length to $L \le 8 m_1 m_2 m_3$.
2. **First-Order Facet Collapse (`vol6_shifted_bound_and_eq`):**
   Avoiding $g \ge 2$ forces at least one shifted coordinate on EACH axis ($|x_{r_1}| \le m_1 - 1$, $|y_{r_2}| \le m_2 - 1$, $|z_{r_3}| \le m_3 - 1$). In 2D, two coordinate shifts cost only $O(1) = -ij$. In 3D, the cofactor expansion $(2m_1 - 1)(C_1 + C_2) + C_2$ costs an entire codimension-1 facet area on every axis, collapsing the exact ceiling from $16 m_1 m_2 m_3$ to
   $$C_3(m_1, m_2, m_3) = 8 m_1 m_2 m_3 + (2m_1 - 1)(2m_2 - 1)(2m_3 - 1) = 16 m_1 m_2 m_3 - 4(m_1 m_2 + m_2 m_3 + m_3 m_1) + 2(m_1 + m_2 + m_3) - 1.$$
3. **Chiral Rigidity and Prime-Free Ideal Collapse (`chiral_plus_prim_iff`, `box3d_davenport4_ceiling_iff`):**
   Equality $|6 \operatorname{Vol}(T)| = C_3$ locks the 4 vertices into exactly 16 chiral tetrahedra ($8$ `ChiralPlus`, $8$ `ChiralMinus` under $(\pm 1)^3$ reflections). Their 4 Cramer determinants satisfy the prime-free Bézout ideal witness
   $$1 = D_X + D_Y + D_Z - D_C - 4 m_1 (m_2 m_3) - 4 m_2 (m_3 m_1),$$
   which collapses $\gcd(D_C, D_X, D_Y, D_Z) = 1$ identically to the single pair condition
   $$\gcd(4 m_2 m_3 - 2 m_3 + 1,\; 4 m_3 m_1 - 2 m_1 + 1) = 1 \;\lor\; \gcd(4 m_2 m_3 - 2 m_2 + 1,\; 4 m_1 m_2 - 2 m_1 + 1) = 1.$$
4. **3D Cube Obstruction vs Consecutive Sharpness:**
   On every cube $(m, m, m)$ ($m \ge 2$), both gcds equal $4m^2 - 2m + 1 \ge 13$, forbidding $C_3$ universally (`cube3d_never_attains_ceiling`, e.g. $D^{(4)}([-2,2]^3) = 79 < 91$). Conversely, every consecutive box $(m,m,m+1)$, $(m,m+1,m+1)$, $(m,m+1,m+2)$ ($m \ge 2$) attains $C_3$ via explicit closed-form polynomial Bézout witnesses (`box3d_sharp_consecutive_families`).

## Layer 4 — Why 3D Support-5 Rank-3 Collapses Below $C_3$, and Pair-vs-Triple Contraction Asymmetry
1. **Re-entry into the Universal 2D-Cone Engine:**
   At support $s = 5$ in rank 3, $\dim \ker(V) = 5 - 3 = 2$ again, so `int_cone_pigeonhole` forces $u + v \le d$ on the two primitive extreme rays $r, s$ (each of support $\le 4$).
2. **Chiral 2-Vertex Intersection Rigidity (`two_chiral_sharing_two_eq`):**
   Every chiral ceiling tetrahedron has 4 coordinate-signature-disjoint vertex types `{C, X, Y, Z}`, and all 6 pairwise coordinate-wise sign products are disjoint between `ChiralPlus` and `ChiralMinus`. Thus any two distinct chiral ceiling tetrahedra share **at most 1 vertex**. Because two support-4 faces of a 5-vector set share 3 vertices, they cannot both attain $C_3$, proving $L \le C_3 - 1$ unconditionally (`box3d_rank3_support5_lt_ceiling`).
3. **Why Triple-Contraction Replaces Pair-Contraction in 3D:**
   Every one of the 6 pairwise sums of $\{v_C, v_X, v_Y, v_Z\}$ agrees in sign on at least one boundary axis and exits $B$. Only the unique triple sum $v_X + v_Y + v_Z = (m_1 - 1, -(m_2 - 1), m_3 - 1)$ cancels all three boundary axes simultaneously and lands inside $B$, yielding an explicit minimal rank-3 support-5 sequence of length $C_3 - 2$ (`box3d_rank3_support5_exists_ceiling_sub_two`).

## Layer 5 — Open Escalation Walls Beyond This Study
1. **Obstructed 3D Boxes (Cubes and Resonant Boxes):** Characterizing the exact second-order drop $C_3(m_1, m_2, m_3) - D^{(4)}(B)$ when $\gcd(A_\pm, B_\pm) > 1$ (e.g., $91 - 79 = 12$ on $[-2,2]^3$ via doubly-shifted $(1,1,2)$).
2. **Exact Gap at 3D Support 5 (`C_3 - 2` vs `C_3 - 1`):** Determining whether any non-chiral-contraction rank-3 support-5 sequence ever attains $C_3 - 1$, or whether the exit of all 6 chiral pairwise sums forces $D^{(5), \text{rank } 3}(B) = C_3 - 2$ for attaining boxes.
3. **Higher Dimensions $d \ge 4$:** Extending the axis-shift column-gcd barrier to $B_d = \prod_{k=1}^d [-m_k, m_k] \setminus \{0\}$ (where support $d+1$ faces Hadamard simplex-volume ceilings minus $(d-1)$-dimensional facet collapse, and support $d+2$ in rank $d$ re-enters `int_cone_pigeonhole`).

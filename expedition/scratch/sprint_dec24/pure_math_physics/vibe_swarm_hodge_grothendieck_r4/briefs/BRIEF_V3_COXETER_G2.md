# Specialist Brief: `vector3-coxeter-g2` (Round 4 Vector 3)

You own **Vector 3** in `vibe_swarm_hodge_grothendieck_r4`. Coordinate with `@lead` and `@adversary-oracle` on the board.

## Settled Context (Do Not Re-Prove)
- On the 27-dimensional Albert algebra $J_3(\mathbb{O})$, the cubic norm $N(X) = \det X = \alpha_1\alpha_2\alpha_3 - \alpha_1 |x_1|^2 - \alpha_2 |x_2|^2 - \alpha_3 |x_3|^2 + 2\operatorname{Re}((x_1 x_2) x_3)$ determines a continuous 84-entry table where 29 continuous readings (19 with a normalized pair fixed) recover all 84 entries on the regular chart, EXCEPT an irreducible $\pm 4t$ sign ambiguity on pairs $p_0 \pm t e_j$ (invisible to the real 84-entry table).
- The 51-ray cone ($3 + 48$) on $J_3(\mathbb{Z}^8)$ has `196,608` facets; the Coxeter integral octonion lattice $\mathbb{O}_{\mathrm{Cox}}$ (240 units, $E_8$ root lattice scaled by $1/\sqrt{2}$ in standard coordinates) generates the **723-ray** rank-1 extremal cone $K_{\mathrm{Cox}} = \operatorname{cone}(\{e_1, e_2, e_3\} \cup \{r(u)\}_{720}) \subset J_3(\mathbb{O}_{\mathrm{Cox}})$ (3 coordinate idempotents + $3 \times 240 = 720$ off-diagonal rank-1 idempotents from the 240 units).

## Your Exact Three Mathematical Targets (Pure Exact `int`/`Fraction`, ZERO Floats)

### Target 3A: Coxeter 723-Ray Cone $K_{\mathrm{Cox}}$ — $W(F_4)/G_2$ Orbit Structure, Facet Normals & Prime Control (`{2,3}` vs $p \ge 5$)
1. Construct all 240 Coxeter integral octonion units explicitly over $\mathbb{Q}$ (`Fraction` with denominators dividing 2) using a standard explicit octonion multiplication table (e.g., Fano plane $(1,2,4)$ cyclic triples, verified to satisfy $|xy|^2 = |x|^2|y|^2$ and $E_8$ lattice closure on all $240 \times 240$ products!).
2. Construct the 723 rank-1 rays of $K_{\mathrm{Cox}} \subset \mathbb{Q}^{27}$ (the 3 diagonal idempotents $E_1, E_2, E_3$ plus the 720 rank-1 matrices of trace 2 with two diagonal 1s and one off-diagonal unit $u \in \mathbb{O}_{\mathrm{Cox}}^\times$, i.e. $E_i + E_j + F_{ij}(u)$).
3. Compute exact extreme facet normals of $K_{\mathrm{Cox}}$ (via exact rational linear algebra / double description / $W(F_4)$-orbit generation starting from seed facets and flipping across ridges to map the Wilson Type-I flop graph and $W(F_4)$ facet orbits!).
4. **Sharp Kill Gate (Prime Control Test):** Factor all nonzero coordinates and determinants/denominators of the primitive integer facet normals of $K_{\mathrm{Cox}}$!
   - Do ALL primitive facet-normal prime factors lie in $\{2, 3\}$ (strict Coxeter/$F_4$ prime control), OR does a prime $p \ge 5$ appear?
   - If ANY primitive facet normal has a prime factor $p \ge 5$, **REFUTE** strict $\{2,3\}$ prime control and exhibit the minimal verified exact integer facet normal + its exact 26 linearly independent incident rays!

### Target 3B: Oriented $G_2$ Fano 3-Form $\varphi(u,v,w)$ Sign Resolution of $\pm 4t$ Blindness
1. Implement the exact compact oriented $G_2$ associative 3-form $\varphi(u,v,w) = \langle u, vw \rangle$ on $\operatorname{Im}(\mathbb{O}) \simeq \mathbb{Q}^7$ (scaling by $\det P = \pm 1$ under $O(7)$ reflections, invariant under $G_2 \subset SO(7)$).
2. Construct the exact sign-blindness pairs $p_0 \pm t e_j$ (where the 84-entry real table is strictly identical on $+t$ and $-t$) and evaluate $\varphi$ on the off-diagonal imaginary octonion triples $(x_1, x_2, x_3)$ of $p_0 + t e_j$ vs $p_0 - t e_j$ (including exact $O(7) \setminus SO(7)$ orientation-flip tests).
3. **Kill Gate:** Either prove with an exact symbolic + arithmetic identity that a single evaluation of $\varphi$ cleanly separates $+t$ from $-t$ (giving exact sign recovery modulo orientation, and characterize the exact locus where $\varphi$ vanishes), OR if $\varphi(u,v,w) \equiv 0$ or takes identical sign on the pair, **REFUTE** $G_2$ 3-form sign recovery!

### Target 3C: 27-Dimensional Symplectic-Compatible Albert Witness (Existence vs Obstruction)
1. Formulate cleanly and explicitly what it means for a nondegenerate skew-symmetric (`Sp(2m)`) bilinear form or symplectic polarization on a 27-dimensional Albert space $J_3(\mathbb{O})$ (or its 26-dimensional trace-zero / 56-dimensional Freudenthal extension $F = \mathbb{Q} \oplus J_3(\mathbb{O}) \oplus J_3(\mathbb{O})^\vee \oplus \mathbb{Q}$) to be compatible with the cubic norm / Jordan product / Hessian ranks `{10, 18, 27}` and stabilizer dimensions `{78, 52, 61, 52}`.
2. Notice immediately: over any field, a nondegenerate skew-symmetric form cannot live on odd dimension `27` ($\det A = 0$ for every $27 \times 27$ skew-symmetric matrix!), whereas `26` (trace-zero $J_3^0(\mathbb{O})$) and `56` (Freudenthal triple system, carrying the canonical $E_7$-invariant symplectic form!) are even!
3. Prove the exact structural theorem cleanly:
   - Exact obstruction on dim `27` (odd-dimensional skew-degeneracy + minimal corank `1` compatible skew forms on $J_3(\mathbb{O})$: characterize exact stabilizer and Jordan compatibility on the `26`-dim trace-zero hyperplane vs the `56`-dim Freudenthal symplectic space!), verified by exact rational linear-system / rank computations!

## Deliverables & Rules
- Write clean standalone Python module `vector3_coxeter_g2.py` (pure stdlib `int`/`Fraction`, zero floats, zero `assert`, zero `/`, `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`) and technical note `VECTOR3_FINDINGS.md`.
- ZERO internal tracking IDs, ZERO host paths, ZERO vendor/model names, ZERO em/en dashes.
- Post concise exact equations, verdict (`PROVED` / `REFUTED` / `PARTIAL`), and file pointers to `@lead` and `@adversary-oracle`.

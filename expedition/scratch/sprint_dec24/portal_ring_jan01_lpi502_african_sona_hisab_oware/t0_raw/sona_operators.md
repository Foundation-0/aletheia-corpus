# LPI-502 sona operators (phase-1)

Sources used as sources, and checked in `t0_raw/sona_mirror_lab.py`.

RAG (read-only): `op:sona_eulerian_mirror_curve`, `tradition:T7_mediterranean_african_gears_sona_gf2`, `track:track-s145-mediterranean-africa-exact-operators`, `portal:P160`. The indexed certificate is `loop_count(m,n) == gcd(m,n)` on all `576` grids with `1 <= m,n <= 24`, of which `359` are monolinear. Reproduced below.

## What Gerdes actually states

Paulus Gerdes, *Geometria Sona de Angola* (the Portuguese text at resistir.info; English edition *Sona Geometry from Angola*, Polimetrica 2006):

- Volume 1 reduces the plain rectangular plait to the Euclidean algorithm. The drawing rule is: lines pass at 45 degrees through the midpoints of a rectangular dot grid and bend only when the boundary reflects them. The number of closed lines is `gcd(m, n)`.
- Volume 2, chapters 5–7, is the mirror-pattern calculus: regular, monolinear, uniform mirror patterns, with geometric construction algorithms. Chapter 6 states that there are nine equally symmetric monolinear mirror patterns of dimensions 3 by 3: two made with two mirrors, the others with four. That is a symmetry-restricted count. It is not `det L'`.

Marcia Ascher, *Ethnomathematics* (1991), is the ethnographic record of the continuous closed line around a dot grid. The gcd count and the mirror-pattern theorems are Gerdes's reconstruction. This note does not pin a theorem number to a page of Ascher that was not opened.

Liu and Toussaint (2009), "A simple algorithm for constructing perfect monolinear sona tree drawings", is the modern construction that turns any spanning tree of a point set into one perfect monolinear drawing by a depth-first meander. That paper is later than Gerdes and is not a Chokwe rule. The labels "class-1" and "class-2" do not appear as a numbered dichotomy in the *Geometria Sona* contents that were searched. The attested split is plaited-mat versus internal mirror patterns. One local Gerdes phrase, "dois tipos de cortes", distinguishes rising diagonals from falling diagonals inside a single composition step.

## Operator P — Gerdes plait (transmission vs normal mirror)

Dots at `(2i+1, 2j+1)` inside the box `[0, 2m] x [0, 2n]`. A ray steps by `(±1, ±1)`. The outer wall reflects. A mirror on a lattice edge flips the component normal to that edge. Absence of a mirror is a straight crossing.

Checked identities:

- On all `576` pairs `1 <= m,n <= 24`, strand count equals `gcd(m, n)` and equals the number of cycles of `t |-> (t mod m, t mod n)`. Monolinear pairs: `359`. Witnesses: `(1,1)->1`, `(2,2)->2`, `(2,3)->1`, `(3,5)->1`, `(4,6)->2`, `(6,6)->6`.
- One composition step: the `4 x 6` plait has 2 strands; the single mirror on the edge `((0,0),(0,1))` drops the count to 1.
- Skein on every mirror toggle: `2 x 2` (32 toggles), `2 x 3` (448 toggles), `3 x 3` (24576 toggles). Every toggle changes the strand count by exactly `+1` or exactly `-1`. No zero change and no jump of size greater than 1, inside this range. From the bare `2 x 3` plait, all 7 single mirrors split `1 -> 2`.

Reading a mirror-set as the complement of a transmitting set `T`:

| grid | `tau = det L'` | plait states with one strand | of which `T` is a spanning tree | monolinear plaits whose `T` is not a tree |
| --- | --- | --- | --- | --- |
| `2 x 2` | 4 | 4 | 4 | 0 |
| `2 x 3` | 15 | 16 | 15 | 1 (the bare plait, `gcd=1`) |
| `3 x 3` | 192 | 240 | 192 | 48 |

Every spanning tree is a monolinear Gerdes plait, on these three grids, by placing mirrors on the complementary edges (`tree_fail = 0`). The converse is false as soon as the grid admits a monolinear plait with a cyclic transmitting set. The bare coprime plait on `2 x 3` is the smallest witness: one closed strand, and the transmitting set is the whole edge set.

Mirror-count profile of the monolinear plaits: `2 x 2` is `{1: 4}`, `2 x 3` is `{0: 1, 2: 15}`, `3 x 3` is `{2: 48, 4: 192}`. Gerdes's nine symmetric `3 x 3` patterns sit inside the unrestricted `240`, on his symmetry filter. They were not re-filtered here.

## Operator R — ribbon / Temperley–Lieb smoothing

For a connected plane graph `G = (V, E)` and `A ⊆ E`, thicken `A`. The number of boundary components of the ribbon is

```
c(A) = |A| - |V| + 2 k(A) = k(A) + ν(A),
```

where `k` is the number of components of `(V, A)`, counting isolated vertices, and `ν = |A| - |V| + k` is the cyclomatic number. Hence `c(A) >= 1` for every `A`, and

```
c(A) = 1  <=>  k(A) = 1 and |A| = |V| - 1  <=>  A is a spanning tree.
```

So the number of monolinear ribbon states is `tau(G) = det L'(G) = T_G(1,1)`.

This identity was checked two ways. The algebraic count was compared with an independent dart permutation (`phi ∘ alpha` on the rotation system, plus one loop per isolated vertex) on every edge subset.

| graph | `|V|` | `|E|` | subsets | `det L'` | dart mismatches | monolinear states |
| --- | --- | --- | --- | --- | --- | --- |
| grid `2 x 2` | 4 | 4 | 16 | 4 | 0 | 4 |
| grid `2 x 3` | 6 | 7 | 128 | 15 | 0 | 15 |
| grid `3 x 3` | 9 | 12 | 4096 | 192 | 0 | 192 |
| `C4` | 4 | 4 | 16 | 4 | 0 | 4 |
| `K4` (plane: triangle plus interior vertex) | 4 | 6 | 64 | 16 | 0 | 16 |
| Chakana / Aztec-2 `L1` ball | 12 | 16 | 65536 | 768 | 0 | 768 |
| `C12` | 12 | 12 | 4096 | 12 | 0 | 12 |

Skein law for Operator R, proved by the same formula and checked on every toggle: adding an edge raises `c` by 1 when its ends already lie in one component, and lowers `c` by 1 when they lie in two components. On `C12` the 12 split toggles are exactly the 12 ways to close a spanning path into the cycle.

Operator R is the statement that matches Kirchhoff, `T_G(1,1)`, and the Liu–Toussaint tree drawing. Operator P is the Chokwe plait. They agree in cardinality on `2 x 2` and disagree on `2 x 3` (`16` versus `15`) and on `3 x 3` (`240` versus `192`).

## Loop polynomial versus `Pal_n^G`

Define `c` by Operator R. Then

```
Z_ribbon(x) = sum_{A ⊆ E} x^{|A|} 2^{c(A)} = 2^{-|V|} Z_FK(q=4, v=2x).
```

The Fortuin–Kasteleyn polynomial is `Z_FK(q, v) = sum_A v^{|A|} q^{k(A)}`. The identity was checked coefficient-wise on every graph with `|E| <= 12` in the table above. The Ising model is the `q = 2` Potts model, a different specialization of the same Tutte polynomial. On `K4`,

```
Z_ribbon = [16, 48, 60, 64, 60, 48, 16]
Z_FK(q=2) = [16, 48, 60, 48, 30, 12, 2]
Z_FK(q=4) = [256, 384, 240, 128, 60, 24, 4]
```

`Pal_n^G` is the finite-graph Moussa moment transform. With `x = exp(-2K)` and `elem_k = sum_{|S|=k} x^{cut(S)}`, the cumulants `L_m` of `sum elem_k t^k` satisfy

```
(1-x)^n Pal_n = (V/2) binom(2n, n) + sum_{m=1}^{n} binom(2n, n+m) (-m L_m).
```

Closed form, used as a check: `Pal_1 = sum_v (1 - x^{d_v}) / (1 - x)`.

Computed through `n = 4`, every coefficient an integer at least 1:

| graph | `Pal_1` | `Pal_2` | `Pal_3` | `Pal_4` |
| --- | --- | --- | --- | --- |
| `K4` | `[4, 4, 4]` | `[12, 24, 36, 32, 16]` | `[40, 120, 240, 328, 312, 192, 64]` | `[136, 544, 1360, 2400, 3144, 3072, 2176, 1024, 256]` |
| `C4` | `[4, 4]` | `[12, 24, 12]` | `[40, 120, 120, 40]` | `[136, 544, 816, 544, 136]` |
| grid `2 x 3` | `[6, 6, 2]` | `[18, 36, 34, 16, 4]` | `[60, 180, 276, 252, 144, 48, 8]` | `[210, 840, 1756, 2328, 2082, 1264, 512, 128, 16]` |

None of these lists equals `Z_ribbon` or `Z_FK(q=2)` on the same graph. The degrees differ. `Z_ribbon` on `K4` is palindromic; `Pal_2(K4)` is not.

Why this does not explain `Pal_n >= 0`. The loop sum is positive because every summand is positive. `Pal_n` is what remains after the logarithm has subtracted disconnected clusters and the binomial transform has been divided by `(1-x)^n`. Those subtractions are exactly the place a negative coefficient could appear. On these three graphs, through `n = 4`, none did. That is consistent with the Swarm AE conjecture and is not a combinatorial cancellation coming from mirror-wall skein.

The honest shared object is the Tutte polynomial. `T_G(1,1)` counts monolinear ribbon sona. The zero-field Ising partition function is the `q = 2` Potts specialization of the same polynomial. `Pal_n` is a coefficient of the magnetic cumulant series, a third extraction.

## Stride orbits (for the hisab side)

A length-32 warp into 32 banks at stride `s` has max-way conflict `gcd(s, 32)`. Checked: `s = 1, 3, 15, 17` are 1-way; `s = 8` is 8-way; `s = 16` is 16-way. The same gcd is the plait strand count of an `s` by `32` rectangle only after swapping roles: the plait of dimensions `m x n` has `gcd(m, n)` strands, and `(32, 15)`, `(32, 1)`, `(31, 2)`, `(15, 8)`, `(8, 3)` were traced as single strands.

The plait gcd is cyclicity of the product group `Z/mZ x Z/nZ`. A shared-memory swizzle that must be bijective along rows, columns, and both diagonals of one modulus `N` is a different condition: `gcd(a, N) = gcd(a-1, N) = gcd(a+1, N) = 1` for the affine address `c + a r`. No `a` satisfies that for `N = 32`. Measured max-way `(row, col, diag, antidiag)`: `N=32, a=1` gives `(1,1,2,32)`; `N=32, a=3` gives `(1,1,4,2)`; `N=31, a=2` gives `(1,1,1,1)`; `N=31, a=1` gives `(1,1,1,31)`. Al-Kishnawi's full `2 x 2` determinant condition is stricter than either the plait gcd or this one-slope test. The numerical collision to settle is that one-slope map, on the odd prime bank.

## `C12` (for the sowing side)

`tau(C_12) = 12`. Operator R has exactly those 12 monolinear states, one for each omitted edge. The critical group of the cycle has the same order. The burning bijection identifies recurrent sandpiles with spanning trees, hence with monolinear ribbon states. It does not identify either set with an Oware position.

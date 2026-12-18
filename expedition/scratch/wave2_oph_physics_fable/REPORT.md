# W2-2 OPH Physics Audit — Full Technical Report

Scope: pure theoretical physics / discrete geometry / Lie algebras / algebraic topology / Lean 4.
All quantitative claims below are machine-checked by `verify_oph_physics.py` (exact `Fraction` /
`Q(sqrt5)` arithmetic, no floats, no bare asserts) — see `verify_oph_physics.out`:
**106/106 checks PASS**, 3x R4 parity identical (SHA-256
`5d82dac0f1ed8758e1961de8347418b709b5c386bfeb897771413a8f63e6eda5` under `-I -B`, `-I -O -B`,
`-I -B -W error`; RC=0 in all three; zero `__pycache__`).

OPH repo audited (read-only clone): `scratch/portal_observer_patch_holography/repo`
(FloatingPragma/observer-patch-holography).

---

## Part 1 — Finite-screen Jacobson stationarity (#1078) and 600-cell/H4 vs icosahedral B6 isotropy

### 1A. Continuum kernel identities (exact Q, pi factored out) — all PASS (1A.1–1A.8)

OPH's causal-diamond kernel (`paper/observers_are_all_you_need.tex:1037`, `C_ell = 4 pi ell^4/15`):

- `int_0^ell 4 pi r^2 (ell^2 - r^2)/(2 ell) dr = (4 pi / 15) ell^4` (check 1A.1); times `2 pi` gives
  `8 pi^2 ell^4 / 15` (1A.2). General dimension: kernel `= Omega_{d-2} ell^d / (d^2 - 1)`, verified d=3..8 (1A.3).
- Unit S^3 small ball: `A(r) = 4 pi r^2 (1 - R r^2/18)`, `V(r) = (4 pi/3) r^3 (1 - R r^2/30)` (1A.4);
  at fixed volume `A = 4 pi ell^2 - (2 pi/15) R ell^4`, i.e. `delta A|_V = -(4 pi ell^4/15) G_uu`
  with `G_uu = R/2` on a static slice (1A.5–1A.6) — Jacobson's continuum chain is arithmetically exact.
- Bookkeeping: `Lambda * A / pi = 12` for any horizon radius (1A.7); fixed cell count gives
  `Lambda_{k+1}/Lambda_k = 1/4` for `20*4^k` equal-area cells (1A.8) — consistent with `Lambda = 12 pi / A`.

### 1B. OPH's own stock identity (prime-log arithmetic) — PASS (1B.1–1B.4)

`S + K = ln Z - D(p || p*)` holds exactly (1B.3); at the reference `p = p* = d/Z` every first
variation vanishes (1B.1–1B.2); off the reference it does not: `d(S+K)[e0-e1] = ln 2` (1B.4).
So OPH's own identity already contains the exact stationarity criterion: stationary iff the tangent
kills `ln Z - D`, which on the carriers reduces to `d<C> = 0` (1D.5).

### 1C. The actual OPH carriers — PASS (1C.1–1C.5, levels 0/1/2)

`model/executable_model/carriers/FEDERATION_LEVEL{0,1,2}.npz` (sha256 pinned in-script):
homes/seams `= 20*4^k / 30*4^k` (V=20/80/320, E=30/120/480); every home has 3 external seams;
faces = 12 pentagons + (0/30/150) hexagons; Euler `V-E+F = 2`; each seam on exactly 2 faces with
opposite sense; combinatorial Gauss–Bonnet `sum (6-len) = 12 = 6 chi`.

### 1D. Fixed-volume stationarity on the real carriers — the #1078 verdict

- Product ensemble (OPH `PREMISES.md:23`, `d sigma/d tau = (15/7)^N exp(-ln5 * C)`):
  stock identity exact with `Z = 3^20` (1D.2); density ratio `p/p* = (15/7)^V 5^(-C)` (1D.3).
- **EXACT WITNESS OF FAILURE (1D.4):** on the L0 contact ball `B_1(home 0)` (V=4),
  `d(S+K)[e_(0111) - e_(1111)] = ln 5 != 0` at fixed volume. General law (1D.5):
  `d(S+K)[e_i - e_j] = (C_i - C_j) ln 5` — stationary iff `d<C> = 0`. Openness `K` is the constant
  `(N - V) ln 3` on the product ensemble (1D.6), hence **cut-blind**: 1D.10 shows K and S of a
  5-cut ring and a 7-cut path at equal V=5 coincide exactly, `(K_path - K_ring)/(A_path - A_ring) = 0`.
- Microcanonical ensemble at fixed global load counts IS stationary: `Z = 20!/(3! 14! 3!) = 775200`,
  conditional law = `p* = d/Z` exactly, every first variation of S+K vanishes (1D.8–1D.9).
- Seam-EPR assignment `S(R) = |cut(R)| ln chi` (1D.11); isoperimetric profile of the full level-0
  screen by exhaustive `2^20` Gray-code enumeration (1D.13): contact balls attain the minimum cut at
  their volume; shells `(r,V,A) = (0,1,3),(1,4,6),(2,10,6),(3,16,6),(4,19,3),(5,20,0)` (1D.12).
- Single-cell swaps at fixed V: `dA >= 0` always, `dA > 0` for some swap (1D.14) — a **one-sided
  minimum, not two-sided stationarity**.
- Discrete area deficit is exactly `A^2 = (6 - n5) V` (1D.16): each enclosed pi/3 defect (5-corner)
  drops `A^2/V` by 1; the deficit is **linear in radius**, `A_flat - A_cone = r`, not cubic as for
  smooth 2D curvature (1D.17). Defect count is level-independent: 12 five-corners, `Lambda*A = 12 pi`
  at every level (1D.19); homes touching a 5-corner: 20/20, 60/80, 60/320 = fraction `3*4^-k` (1D.18)
  — flat almost everywhere.

**Verdict (1a): the variational premise `delta(S_ent + A/4G)|_{delta V=0} = 0` FAILS as an exact finite
witness on OPH's own level-0 records (`d(S+K) = ln 5 != 0`), and OPH's premise table itself concedes
stationarity "has not been read on the records" (issue #1078). The failure is not an error in
Jacobson's continuum algebra (1A is exact) but a discrete obstruction: on the seam net the entropy
sees only the cut count while the openness/area term is cut-blind, so fixed volume does not fix the
variation. Necessary-and-sufficient finite condition: `d<C> = 0` on the tangent cone of reachable
record configurations; the microcanonical ensemble satisfies it exactly. `w = -1` cell-count rigidity
is a continuum-limit statement: the icosahedral curvature defect is a level-independent topological
datum (`A^2 = (6-n5)V`, 12 defects, `Lambda A = 12 pi`), and flat-almost-everywhere (`3*4^-k`) is
what recovers continuum stationarity in the limit.**

### 1E. Dispersion: icosahedral C4/B0/B6 and the 600-cell/H4 cancellation — exact in Q(sqrt5)

Matches OPH verbatim: `paper/deriving_standard_model_gauge_structure_from_observer_overlap_consistency.tex:1799,1802`,
`paper/screen_microphysics_and_observer_synchronization.tex:1355,1357`; Lean defs
`Lean/Screen/A5PrimitivePortPrediction.lean:41` (`B6 := 2/7875`), `Lean/Screen/A5OrbitRaySeparation.lean:36`
(`edge30 => -1/12600`).

- Ports/seams/faces: `|v|^2 = phi+2`, `|e|^2 = 4`, `|f|^2 = 6+9 phi` (2A.1); `M2 = (N/3) r^2`,
  `M4 = (N/5) r^4` on all three orbits — no anisotropy through degree 5 (2A.2).
- Degree-6 remainder is a single harmonic `I6` on all orbits, values `-5/16` (seam), `-5/9` (face),
  normalised 1 at ports (2A.3–2A.5).
- `C4 = -a^2/20`, `B0 = a^4/840`, `B6 = 2 a^4/7875` (port) vs `-a^4/12600` (seam) (2A.6–2A.7);
  `B6/C4^2 = 32/315` vs `-2/63`; `B6_port/B6_seam = -16/5` (2A.8). **`C4` and `B0` are orbit
  independent: any 3D 4-design gives -1/20, any 6-design 1/840 (2A.9)** — this is the exact cross-link
  to Foundation-0 (see Part 3). O(a^2) term is isotropic but boost-violating: `v_g = 1 - (3/40) a^2 k^2` (2A.10).
- **Exact B6 cancellation (2B):** ports:seams weighted **25:32** give `B6 = 0` (2B.1);
  ports:faces **25:27** give `B6 = 0` (McLaren's 32-point degree-9 rule, 2B.2); the 25:32 stencil is a
  weighted spherical 9-design (2B.3); all three orbits with weights **625:512:243** kill `I6` and `I10`
  together — a weighted 11-design (2B.5). Single orbits are only 5-designs (2B.4).
- **600-cell / H4 (2C):** the 120 icosians (cleared coords in `Z[phi]`, `|q|^2 = 4`) are closed under
  multiplication (2C.1); `2.A5` element orders `{1:1, 2:1, 3:20, 4:30, 5:24, 6:20, 10:24}` (2C.2);
  inner-product distribution from a vertex `1,12,20,12,30,12,20,12,1` (2C.3); vertex figure is an
  icosahedron (2C.4). Sidelnikov equalities hold for k=1..5 and **fail at k=6** — the 600-cell is a
  spherical **11-design**, not 12 (2C.5–2C.6, defect `(491520, 0)` cleared). Full moments isotropic
  through degree 10; `D(k) = k^2 - (a^2/24) k^4 + (a^4/1152) k^6 - ...` SO(4)-isotropic through k^10 (2C.7–2C.8).
  Projected to 3D (shells of 12,20,12,30,12,20,12 hop vectors): **B6 = B8 = B10 anisotropy = 0** (2C.9).

**Verdict (1b): YES — a higher spherical design cancels the B6 anisotropy exactly.** The 600-cell/H4
120-vertex polytope (t=11 design vs icosahedron t=5) has vanishing B6/B8/B10 in its projected 3D
stencil, and even on the plain icosahedron the mixed orbit stencils 25:32, 25:27, 625:512:243 cancel B6
exactly in exact Q. The residual obstruction is `O(a^2)` boost violation (`v_g = 1 - (3/40)a^2 k^2`),
not the `O(a^4)` B6 splitting.

---

## Part 2 — Seam-net nonabelian Čech holonomy and Z6 global-form uniqueness

### 3A. Binary icosahedral group — PASS (3A.1–3A.10)

`2.A5` is perfect (commutators generate all 120 elements; `Hom(2.A5, U(1)) = 0`) (3A.1); unique
involution `-1`, central (3A.2); `A5` has no element of order 6, hence no `Z6` in `A5` (OPH's
`A5NoZ6`) (3A.3); `2.A5` has 20 elements of order 6 — **`Z6` lives only on the double cover** (3A.4);
the section cocycle satisfies the 2-cocycle identity on all 216000 triples, the extension is non-split
(both lifts of each involution have order 4), Brauer witness: commuting involutions lift to
anticommuting elements `[a^, b^] = -1` (3A.5–3A.7); presentation `<2,3,5>`: `r^2=s^3=t^5=rst=-1` with
orders (4,6,10) (3A.8); the 12 ports are one conjugacy class, stabiliser cyclic of order 10 (3A.9–3A.10).

### 3B. Group cohomology from the bar complex — PASS (3B.1–3B.3)

- `dim H^2(A5; F_2) = 1` — the class of `2.A5` is the unique nonzero class (Schur multiplier `Z_2`);
  rank of the generator-reduced cocycle equations over F_2 = 3539 (3B.2).
- `dim H^2(A5; F_3) = 0` — no `Z_3`-central twist exists; rank over F_3 = 3540 (3B.3).

### 3C. The four global forms — PASS (3C.1–3C.10)

`G_Gamma = (SU(3) x SU(2) x U(1)) / Gamma`, `Gamma <= Z6`; `ker Psi` cyclic of order 6 generated by
`(e^{-2 pi i/3}, -1, e^{i pi/3})` (3C.1); exactly four subgroups (3C.2).
**The Brauer commutator `kappa = (1, -1_2, 1)` lies in NO Gamma** (3C.3) ⇒ `2.A5` embeds in every
`G_Gamma` and `A5` lifts to none (3C.4). `kappa` equals the hypercharge rotation `z = -1` exactly in
the forms `Gamma = Z2` and `Z6` (3C.5). OPH's own sphere-class diagnostic: `N in (6/|Gamma|) Z`,
generators 6,3,2,1 for `|Gamma| = 1,2,3,6` (3C.6). With the A5-equivariant even-degree constraint
(orbit divisors 12,20,30, gcd 2; tangent bundle Euler 2 on the orbifold `S^2(2,3,5) = S^3/2.A5`),
`Z6` and `Z3` realise the same classes (2Z), `Z2` and `1` the same (6Z) (3C.8–3C.10).

### 3D. Seam-net 2-complexes at levels 0/1/2 — PASS (3D.1–3D.4)

Cycle rank 11/41/161; face relators kill every generator: **pi_1 = 1 on the closed screen** (3D.1).
A `2.A5`-valued seam cochain fixed on a tree and completed by flatness is flat on ALL faces and is a
coboundary (3D.2). One puncture leaves `pi_1 = 1` (no flux); two antipodal punctures leave `pi_1 = Z`
(3D.3). `dim H^1(screen; F_p) = 0 / 0 / 1` (closed / one / two punctures) for p = 2, 3 — the flat `Z6`
flux menu is `{0} / {0} / Z6` (3D.4).

**Verdict (2): the A5 / 2.A5 seam-net holonomy does NOT force the unique Z6 quotient.** All four
competing global forms `{1, Z2, Z3, Z6}` survive the cohomological test: the Brauer commutator
`kappa = (1,-1,1)` lies in no `Gamma <= Z6`, so `2.A5` embeds in every candidate and flat seam cocycles
are coboundaries on the closed screen at all three levels. `H^2(A5;F_2) = Z_2` (the double cover) and
`H^2(A5;F_3) = 0` are exact. What actually separates the forms is not holonomy but the
matter/charge side: the even-degree line-bundle constraint collapses the menu to two effective classes
(2Z vs 6Z), and OPH's own Lean concedes the point — `Lean/Screen/Z6Descent.lean:79`
`four_admissible_global_forms` ("does not select a physical global form") and
`code/a5_closure/manifests/global_form_semantic_artifact.json:74` has `"passed": false`.
**Z6 uniqueness requires the matter-representation axioms (OPH's `prop:z6-matter`), not the seam-net
1-cocycle monodromy; the topological obstruction to uniqueness is exactly `kappa`, and it is nontrivial in
all four forms.**

---

## Part 3 — Exact-operator braid with Foundation-0 and the upstream Lean PR

Foundation-0 repos surveyed read-only (`gh api` / `gh pr list`, open PRs per SOP-9); fetched files in `_gh/`.

### Exact-operator transfers (Stage A -> B, no vocabulary smuggling)

1. **Fourth-moment design isotropy — the exact braid for (1b).** OPH check 2A.9 (any 3D 4-design gives
   `C4 = -1/20`) is the *same theorem* as Foundation-0/continuum PR **#35** (`lattice-isotropy-upgrade`,
   639 decls), `packages/lattice-isotropy-upgrade/LatticeIsotropy/FourDesignIsotropy.lean:221`:
   `elastic_quartic_isotropic_of_four_design` — exact rotational isotropy for ALL n and ALL directions
   `u` whenever `alpha = 3*beta`, with the strict anisotropy witness `elastic_quartic_anisotropic_witness`
   (line 230) when `alpha != 3*beta`. Both sides are the single operator "`sum_i u_i^{otimes 4}`
   isotropic iff the point set is a 4-design" — zero vocabulary smuggling.
2. **600-cell / H4 geometry.** OPH's `B6=B8=B10=0` projected stencil (2C.9) braids with continuum #35's
   `V120Geometry.lean`: exact 120 vertices of `2*V120` in `Z[phi]^4`, `v120_card_120`, uniform
   `normSq = 4`, kissing degree 12 at every vertex, explicit tetrahedral cell — the same `H4`/icosian
   object OPH uses for the 11-design.
3. **Sidelnikov moment equalities** (2C.5–2C.6) braid with `_gh/sidelnikov.lean` (Foundation-0) — same
   sum-of-powers design test, design strength 11 confirmed by the k=6 defect `(491520, 0)`.
4. **Jacobson/entropy chain** (1A–1D) braids with Foundation-0/gravity `CLAIMS.md` (Bekenstein/AQUAL
   horizon accelerations, C-07/C-13/C-18) and continuum's Schur-complement studies
   (`packages/kahler-schur-ptkrein`, `_gh/kahler_schur.lean`, `_gh/ptkrein.lean`) — Kähler–Schur–Plücker
   braids with OPH's Busch–Gleason/Kähler state geometry; continuum #81 (Gale duality, tight frames,
   Pfaffian–Plücker in Lean) is the formal counterpart.
5. **Kerr algebraic units** braid with Foundation-0/fractals **#68** ("Classify the roots and rational
   factors of the leading Kerr threshold") and **#70** ("Classify quadratic and cubic units at the
   subextremal Kerr threshold").

### Lean 4 feasibility of "compact simple dim <= 12 = su(2), su(3), so(5)"

OPH takes this as given at `Lean/Screen/A5OPH.lean:936` ("Taking that list as given", citing Knapp;
docstring flags the Killing–Cartan classification as **not in Mathlib**; paper:
`deriving_standard_model_gauge_structure...tex` thm:current-algebra). Mathlib v4.29.1 survey (`_gh/ml_*.lean`):
`Algebra/Lie/Weights/{IsSimple,RootSystem,Killing}.lean` (incl. `IsKilling.finrank_rootSpace_eq_one`),
`LinearAlgebra/RootSystem/{Base,Finite,CartanMatrix,GeckConstruction}`, `Algebra/Lie/Semisimple/Basic.lean`
(`isSimple_iff_of_not_isLieAbelian`) — real infrastructure, but **no full classification of compact
simple Lie algebras by dimension**.
**Verdict: the full Killing–Cartan classification is NOT PR-sized** (multi-month formalization).
A bounded upstream PR is feasible only in downgraded form: the dimension-exclusion arithmetic actually
used by OPH's trichotomy — `11 = 3+8`, `12 = 3+3+3+3` excluded — via root-system dimension counting
(`dim = |Phi| + rank`, Cartan-matrix determinant arithmetic in `ml_cm.lean`/`ml_fin.lean`), i.e. a
corollary of what `A5OPH.lean` already assumes. Concrete PR candidate: formalize
`SimpleDims = {3,8,10}` dimension-exclusion lemmas as a zero-sorry complement to `A5OPH.lean`,
leaving the full classification as a cited input (SOP-23).

---

## Part 4 — SOP-27 Why-Peel (3 layers) on the sharpest obstruction

Sharpest surprise across (1)–(3): **the finite-screen stationarity premise fails exactly, while the
global form is not forced — both failures trace to one combinatorial datum.**

- **Why 1 — Why is `delta(S+K)|_{delta V=0} != 0` on the level-0 carrier?** Because the product
  ensemble's density ratio is `p/p* = (15/7)^V 5^(-C)`: `S+K` varies with the cut count `C` at fixed
  volume; `d(S+K)[e_i - e_j] = (C_i - C_j) ln 5` (witness: `ln 5`, 1D.4–1D.5).
- **Why 2 — Why doesn't fixed volume pin the cut count?** Because openness `K = (N-V) ln 3` depends
  only on `|R|` (zero mutual information across the cut) and the seam-EPR entropy is
  `S(R) = |cut(R)| ln chi`: the ensemble's entropy sees the cut, the area functional does not
  (1D.6, 1D.10–1D.11). Fixed volume leaves a nonzero tangent cone of distinct cut counts.
- **Why 3 — bedrock.** The obstruction is combinatorial/topological, not analytic:
  `A^2 = (6 - n5) V` exactly on the icosahedral seam net — the area deficit is precisely the
  `pi/3` curvature defect per 5-corner, level-independent (12 defects, `Lambda A = 12 pi`), and the
  deficit is linear in radius, not cubic. Continuum Jacobson stationarity (`w = -1` rigidity) is
  recovered only in the flat-almost-everywhere limit (fraction `3*4^-k` of homes touch a 5-corner,
  1D.18–1D.19). **Bedrock: finite-screen stationarity is a theorem about a discrete isoperimetric
  profile with 12 topological defects, not a finite-instance of the continuum variational premise.**

---

## Verification receipt

- Script: `verify_oph_physics.py` (1433 lines, exact `fractions.Fraction` / `Q(sqrt5)` / prime-log
  vectors; no floats; no bare asserts — the only "assert" string is in the module docstring).
- Output: `verify_oph_physics.out` — 154 lines, `RECEIPT verify_oph_physics.py checks passed: 106 / 106`,
  `ALL CHECKS PASSED`.
- 3x R4 parity: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` all RC=0 with identical
  SHA-256 `5d82dac0f1ed8758e1961de8347418b709b5c386bfeb897771413a8f63e6eda5`; zero `__pycache__`.
- Harvest: `HARVESTED_NOTES.md` — 55 assistant text/thinking/command blocks + 43 keyword-relevant tool
  results parsed from `w2_oph_fable.log` (1.7 MB JSONL read via a small `python3 -I -B` reader; raw log
  never dumped).

## Concrete PR candidates (no PRs opened, per instructions)

- **Upstream OPH:** (i) issue #1078 material — attach the exact `ln 5` finite witness and the
  `d<C> = 0` criterion to the stationarity premise; (ii) zero-sorry dimension-exclusion complement to
  `Lean/Screen/A5OPH.lean:936` (`SimpleDims = {3,8,10}` arithmetic); (iii) note that
  `Z6Descent.four_admissible_global_forms` + `global_form_semantic_artifact.json ("passed": false)`
  already concede global-form non-uniqueness — our `kappa`-in-no-Gamma computation sharpens it.
- **Foundation-0:** (i) continuum #35 — merge `FourDesignIsotropy.lean` / `V120Geometry.lean`
  against OPH 2A.9 / 2C as a cross-repo certificate of fourth-moment design isotropy and 600-cell
  11-design strength; (ii) fractals #68/#70 — Kerr-threshold unit classification as the algebraic
  companion to the Jacobson `Lambda = 12 pi / A` bookkeeping; (iii) gravity #40 — AeST charge-inertia
  classification braids with the seam-net flux menu `{0}/{0}/Z6}`.

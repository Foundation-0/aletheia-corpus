import Ising.Shared.LowTemperature.Expansion.GasLimit
import Ising.Shared.LowTemperature.Analysis.ZeroFree
import Ising.Shared.HighField.Virial.Definitions

/-!
# The low-temperature section, audit part QL: definitions

Objects for the assertions of the low-temperature section of
`manuscript/ising_obstructions_combined.tex` (l.1107-1303) that the third audit lists as not yet
stated as written (entries PM1, MAY, COp3, KP, CT2, CT3, CT4, CT5). The cube is
`Λ_L = [0, L)³` (`lowT_cube L`; the tex uses `{1, …, L}³`, a translate), `Q` is the variable `0`
and `V` the variable `1`.

**Abstract hard-core gases.** For a set `P` of polymers with an incompatibility relation `inc`
(symmetric and reflexive in all statements) and activities `w`:
* `combQL_gasFam inc Λ`: the families of pairwise compatible polymers of `Λ`;
* `combQL_gasXi inc w Λ = Σ_F ∏_{γ ∈ F} w γ`: the hard-core partition function;
* `combQL_ursell inc γ = Σ_{G connected on {1..n}} ∏_{ij ∈ E(G)} η_{ij}`, `η_{ij} = -1` if
  `γ_i`, `γ_j` are incompatible and `0` otherwise: the Ursell function `φ(γ_1, …, γ_n)` of an
  ordered tuple (`φ(γ_1) = 1`, and `φ` of the empty tuple is `0`).

**Site polymers** (l.1103-1111). A polymer is a nearest-neighbour connected set of sites
(`combQL_polymers L`: those inside `Λ_L`), two polymers are incompatible (`combQL_inc`) if they
overlap or a nearest-neighbour bond joins them; `combQL_mayerTerm L n e` is the coefficient of
`Q^{e₀} V^{e₁}` in the `n`-th term of the connected-graph series `lt:eq:mayer`.

**Translation classes** (l.1140-1151). `combQL_span d U` is the coordinate span of `U` in
direction `d`, `combQL_placeCount U L = (L - s_x)₊ (L - s_y)₊ (L - s_z)₊` and
`combQL_classes n e` the normalised representatives of the translation classes of `n`-tuples of
polymers with exponent `e`.

**Boundary contours** (l.1257-1267). A bond `(v, i)` stands for its dual unit plaquette, the
unit square centred at `v + e_i/2` perpendicular to `e_i`; the dual vertex `c + (½, ½, ½)` is
encoded by `c ∈ ℤ³`. `combQL_corners b` are the four dual vertices of the plaquette `b`,
`combQL_plaqGraph` joins two distinct plaquettes sharing a dual vertex, `combQL_bdry S` is the
complete boundary of `S` (the bonds of `ℤ³` with exactly one end in `S`), `combQL_evenEdges γ`
says that every elementary square of `ℤ³` contains an even number of bonds of `γ` (the four
bonds of the square `(y; d, d')` are exactly the four dual plaquettes incident to one dual edge,
`combQL_dualEdge_iff` in `CombQLCount.lean`), `combQL_isContour` is the tex's notion of contour,
`combQL_contours L` the contours with filling in `Λ_L`, `combQL_touch` the incompatibility
"share a dual vertex", `combQL_dirCount i γ = n_i(γ)` and `combQL_contourWeight`,
`combQL_contourAct` the activity `Q^{n_x/2} V^{(n_y + n_z)/2}`.
-/

set_option autoImplicit false

namespace Ising3D

/-! ### Abstract hard-core gases -/

open Classical in
/-- The families of pairwise compatible polymers of `Λ`: the subsets `F ⊆ Λ` no two distinct
members of which are incompatible. -/
noncomputable def combQL_gasFam {P : Type*} (inc : P → P → Prop) (Λ : Finset P) :
    Finset (Finset P) :=
  Λ.powerset.filter fun F ↦ ∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → ¬inc γ γ'

/-- The hard-core polymer partition function `Ξ(Λ) = Σ_F ∏_{γ ∈ F} w γ`, the sum running over
the families of pairwise compatible polymers of `Λ` (the empty family contributes `1`). -/
noncomputable def combQL_gasXi {P R : Type*} [CommSemiring R] (inc : P → P → Prop) (w : P → R)
    (Λ : Finset P) : R :=
  ∑ F ∈ combQL_gasFam inc Λ, ∏ γ ∈ F, w γ

open Classical in
/-- The Ursell function of an ordered tuple `(γ_1, …, γ_n)` of polymers, repetitions allowed:
`φ(γ_1, …, γ_n) = Σ_G ∏_{{i,j} ∈ E(G)} η_{ij}`, the sum over the connected graphs `G` with
vertex set `{1, …, n}`, `η_{ij} = -1` for incompatible pairs and `0` otherwise. -/
noncomputable def combQL_ursell {P : Type*} (inc : P → P → Prop) {n : ℕ} (γ : Fin n → P) : ℤ :=
  ∑ H ∈ blockRed_connGraphs n, ∏ i : Fin n, ∏ j : Fin n,
    if i < j ∧ H.Adj i j then (if inc (γ i) (γ j) then (-1 : ℤ) else 0) else 1

/-- The multiplicity vector of a tuple: `γ ↦ (number of indices i with γ_i = p)_p`. -/
noncomputable def combQL_tupleType {P : Type*} {n : ℕ} (γ : Fin n → P) : P →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (γ i) 1

/-! ### Site polymers -/

open Classical in
/-- The polymers of `Λ_L`: the nearest-neighbour connected (hence nonempty) sets of sites of
`Λ_L`. -/
noncomputable def combQL_polymers (L : ℕ) : Finset (Finset Site) :=
  (lowT_cube L).powerset.filter fun γ ↦
    (blockRed_cubicGraph.induce (γ : Set Site)).Connected

/-- Two polymers are incompatible if they overlap or a nearest-neighbour bond joins them. -/
def combQL_inc (γ γ' : Finset Site) : Prop := ¬ottPolymer_sep blockRed_cubicGraph γ γ'

/-- The weight `Q^{A(γ)} V^{B(γ)}` of a polymer, as a polynomial. -/
noncomputable def combQL_polyWeight (γ : Finset Site) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ lowT_A γ * MvPolynomial.X 1 ^ lowT_B γ

open Classical in
/-- The coefficient of `Q^{e₀} V^{e₁}` in the `n`-th term of the connected-graph series
`lt:eq:mayer`: `(1/n!) Σ φ(γ_1, …, γ_n)` over the ordered `n`-tuples of polymers of `Λ_L` with
`Σ_i A(γ_i) = e₀` and `Σ_i B(γ_i) = e₁`. -/
noncomputable def combQL_mayerTerm (L n : ℕ) (e : Fin 2 →₀ ℕ) : ℚ :=
  (1 / (n.factorial : ℚ)) *
    ∑ γ ∈ (Fintype.piFinset fun _ : Fin n ↦ combQL_polymers L).filter
      (fun γ ↦ ∑ i, lowTM_expo (γ i) = e), (combQL_ursell combQL_inc γ : ℚ)

/-! ### Translation classes and placements -/

/-- The coordinate span of `U` in direction `d`: the largest minus the smallest `d`-coordinate
of a site of `U` (and `0` for the empty set). -/
noncomputable def combQL_span (d : Fin 3) (U : Finset Site) : ℕ :=
  if h : U.Nonempty then (U.sup' h (fun v ↦ v d) - U.inf' h (fun v ↦ v d)).toNat else 0

/-- The placement count `N_L = (L - s_x)₊ (L - s_y)₊ (L - s_z)₊` of a set with coordinate spans
`s_x, s_y, s_z` (the subtraction of natural numbers is truncated). -/
noncomputable def combQL_placeCount (U : Finset Site) (L : ℕ) : ℕ :=
  ∏ d : Fin 3, (L - combQL_span d U)

open Classical in
/-- The normalised representatives of the translation classes of ordered `n`-tuples of polymers
with exponent `e = (a, m)`: the tuples of polymers inside the cube `[0, d(m))³` whose union
touches the three coordinate planes through the origin, with `Σ_i A(γ_i) = a` and
`Σ_i B(γ_i) = m`. -/
noncomputable def combQL_classes (n : ℕ) (e : Fin 2 →₀ ℕ) : Finset (Fin n → Finset Site) :=
  (Fintype.piFinset fun _ : Fin n ↦ combQL_polymers (lowT_d (e 1))).filter fun γ ↦
    (∑ i, lowTM_expo (γ i) = e) ∧ ∀ d : Fin 3, ∃ i, ∃ v ∈ γ i, v d = 0

/-! ### Dual plaquettes and contours -/

/-- The four dual vertices of the dual plaquette of the bond `(v, i)`; the dual vertex
`c + (½, ½, ½)` is encoded by `c`: `c_i = v_i` and `c_j ∈ {v_j - 1, v_j}` for `j ≠ i`. -/
def combQL_corners (b : Site × Fin 3) : Finset Site :=
  Fintype.piFinset fun j : Fin 3 ↦ if j = b.2 then {b.1 j} else {b.1 j - 1, b.1 j}

/-- The vertex-adjacency graph of dual plaquettes: two distinct plaquettes are adjacent when
they share a dual vertex. -/
def combQL_plaqGraph : SimpleGraph (Site × Fin 3) :=
  SimpleGraph.fromRel fun b b' ↦ ∃ c, c ∈ combQL_corners b ∧ c ∈ combQL_corners b'

/-- The complete boundary of a finite set `S` of sites: the bonds `(v, i)` of `ℤ³` with exactly
one of `v`, `v + e_i` in `S`. -/
def combQL_bdry (S : Finset Site) : Finset (Site × Fin 3) :=
  Finset.univ.biUnion fun i : Fin 3 ↦ (lowT_bdry i S).image fun v ↦ (v, i)

/-- The even-edge condition: every elementary square `(y; d, d')` of `ℤ³` contains an even
number of bonds of `γ`, i.e. an even number of plaquettes of `γ` is incident to every dual
edge. -/
def combQL_evenEdges (γ : Finset (Site × Fin 3)) : Prop :=
  ∀ (y : Site) (d d' : Fin 3), d ≠ d' →
    peierlsInd γ (y, d) + peierlsInd γ (y, d') + peierlsInd γ (y + unitVec d', d) +
      peierlsInd γ (y + unitVec d, d') = 0

/-- A contour: a (nonempty) finite set of plaquettes which is connected for vertex adjacency
and has an even number of incident plaquettes at every dual edge. -/
def combQL_isContour (γ : Finset (Site × Fin 3)) : Prop :=
  (combQL_plaqGraph.induce (γ : Set (Site × Fin 3))).Connected ∧ combQL_evenEdges γ

/-- Two sets of plaquettes are incompatible when they share a dual vertex (a common plaquette
or two plaquettes with a common dual vertex). -/
def combQL_touch (γ γ' : Finset (Site × Fin 3)) : Prop := ¬ottPolymer_sep combQL_plaqGraph γ γ'

open Classical in
/-- The contours with filling in `Λ_L`: the complete boundaries of the sets `T ⊆ Λ_L` that are
connected for vertex adjacency. -/
noncomputable def combQL_contours (L : ℕ) : Finset (Finset (Site × Fin 3)) :=
  ((lowT_cube L).powerset.image combQL_bdry).filter fun γ ↦
    (combQL_plaqGraph.induce (γ : Set (Site × Fin 3))).Connected

/-- `n_i(γ)`: the number of plaquettes of `γ` perpendicular to the direction `i`. -/
def combQL_dirCount (i : Fin 3) (γ : Finset (Site × Fin 3)) : ℕ := (γ.filter fun b ↦ b.2 = i).card

/-- The activity `Q^{n_x/2} V^{(n_y + n_z)/2}` of a contour, as a polynomial. -/
noncomputable def combQL_contourWeight (γ : Finset (Site × Fin 3)) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ (combQL_dirCount 0 γ / 2) *
    MvPolynomial.X 1 ^ ((combQL_dirCount 1 γ + combQL_dirCount 2 γ) / 2)

/-- The activity `q^{n_x/2} u^{(n_y + n_z)/2}` of a contour at a complex point `(q, u)`. -/
noncomputable def combQL_contourAct (q u : ℂ) (γ : Finset (Site × Fin 3)) : ℂ :=
  q ^ (combQL_dirCount 0 γ / 2) * u ^ ((combQL_dirCount 1 γ + combQL_dirCount 2 γ) / 2)

end Ising3D

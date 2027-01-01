import Ising.PaperII.Automata.Cofactors.Main
import Ising.Shared.Lattice.Series.TorusHtMain

/-!
# Stage AK: definitions of the periodic matching representation (tex l.2236-2422)

Section `mod:sec-fisher` of `manuscript/cubic_ising_ams.tex` decorates the cubic torus
`T_L = (ℤ/L)³` (`InfraSite L`, edges `infraEdges L`) by an eighteen-vertex gadget per cell.

* The gadget (Definition `mod:def-decoration`): labels `Fin 18`, the four triangles
  `cubAK_triangle`, the nine reference pairs `cubAK_refPair`, the twenty-one local edges
  `cubAK_localEdges`, the stub labels `cubAK_out i = 1, 3, 5` (the paper's `a_i`) and
  `cubAK_in i = 7, 9, 11` (the paper's `b_i`), `i : Fin 3` standing for the direction `e_{i+1}`.
* The decorated graph `𝒟_L`: vertices `cubAK_Vtx L = InfraSite L × Fin 18`, ordered
  lexicographically by `(u₁, u₂, u₃, α)` with `u_i ∈ {0, …, L-1}` (the order is the order of the
  mixed-radix key `cubAK_key`); local edges `cubAK_localSet L`, physical edges
  `cubAK_phys L u i = {(u, a_i), (u + e_i, b_i)}` (`cubAK_physSet L`), all edges `cubAK_edges L`.
* The unsigned matrix `W_L(z)` (`cubAK_WL`: weight `1` on local and `z` on physical edges), the
  orientation signs `cubAK_eps` (intercell edges oriented in the positive coordinate direction,
  local edges upwards) and the skew matrix `A_L(z) = cubAK_AL` (the signed matrix of
  Definition `mod:def-matchings`), the `18 × 18` matrix `A₀ = cubAK_A0`. The variable `z` is any
  element of any commutative ring; the paper's matrices over `ℤ⟦z⟧` are `z = PowerSeries.X`.
* The proof objects of Lemma `mod:lem-bijection`: the active edge set `cubAK_active L M` of a
  matching, the reference matching `cubAK_refMatching L`, and the local matching
  `cubAK_localMatch F` determined by a set `F` of active stubs.
* The Laurent symbol `𝒜(z, X) = A₀ + z ∑_i (X_i E_{a_i b_i} - X_i⁻¹ E_{b_i a_i})`
  (`cubAK_symbol`) as a matrix over `Λ⟦z⟧`, `Λ = ℤ[X₁^{±1}, X₂^{±1}, X₃^{±1}]`
  (`cubAK_Lau = AddMonoidAlgebra ℤ (Fin 3 → ℤ)`), its inverse `𝒢 = cubAK_G`, the Green
  coefficients `g(r; k) = cubAK_g r k`, the torus Green function `G_L = cubAK_GL L`.
* The ordinary matrices: `Â = cubAK_Ahat` over `ℤ[z, X₁, X₂, X₃]` (`MvPolynomial (Fin 4) ℤ`,
  variable `0` is `z`, variable `i.succ` is `X_{i+1}`), the substitution `z ↦ z X₁X₂X₃` on
  coefficients (`cubAK_shift`) and `Ĝ = 𝒢(z X₁X₂X₃, X) = cubAK_Ghat`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### The cell gadget -/

/-- The four triangles `(0, 2, 12)`, `(4, 13, 14)`, `(6, 15, 16)`, `(8, 10, 17)` of the cell
gadget (Definition `mod:def-decoration`). -/
def cubAK_triangle : Fin 4 → Fin 18 × Fin 18 × Fin 18 :=
  ![(0, 2, 12), (4, 13, 14), (6, 15, 16), (8, 10, 17)]

/-- The nine reference pairs `(0,1), (2,3), …, (16,17)` (equation `mod:eq-reference-pairs`). -/
def cubAK_refPair : Fin 9 → Fin 18 × Fin 18 :=
  ![(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15), (16, 17)]

/-- The twelve edges of the four triangles. -/
def cubAK_triEdges : Finset (Sym2 (Fin 18)) :=
  univ.biUnion fun j ↦
    {s((cubAK_triangle j).1, (cubAK_triangle j).2.1),
      s((cubAK_triangle j).1, (cubAK_triangle j).2.2),
      s((cubAK_triangle j).2.1, (cubAK_triangle j).2.2)}

/-- The nine reference edges. -/
def cubAK_refEdges : Finset (Sym2 (Fin 18)) :=
  univ.image fun j ↦ s((cubAK_refPair j).1, (cubAK_refPair j).2)

/-- The twenty-one local edges of a cell: the triangle edges and the reference pairs. -/
def cubAK_localEdges : Finset (Sym2 (Fin 18)) :=
  cubAK_triEdges ∪ cubAK_refEdges

/-- The outgoing stub `a_i ∈ {1, 3, 5}` of direction `e_{i+1}` (`i : Fin 3`). -/
def cubAK_out : Fin 3 → Fin 18 := ![1, 3, 5]

/-- The incoming stub `b_i ∈ {7, 9, 11}` of direction `e_{i+1}` (`i : Fin 3`). -/
def cubAK_in : Fin 3 → Fin 18 := ![7, 9, 11]

/-- The six stub labels `1, 3, 5, 7, 9, 11`. -/
def cubAK_stubs : Finset (Fin 18) :=
  univ.image cubAK_out ∪ univ.image cubAK_in

/-- The skew-symmetric `18 × 18` matrix `A₀` over a commutative ring: its entries above the
diagonal are `1` on the twenty-one local edges and `0` elsewhere. -/
def cubAK_A0 (R : Type*) [CommRing R] : Matrix (Fin 18) (Fin 18) R :=
  Matrix.of fun α β ↦ if s(α, β) ∈ cubAK_localEdges then (if α < β then 1 else -1) else 0

/-! ### The decorated graph `𝒟_L` -/

/-- The vertices `(u, α)` of the decorated graph `𝒟_L`: a cell `u` of the torus and a label. -/
def cubAK_Vtx (L : ℕ) : Type := InfraSite L × Fin 18

/-- The vertex set of `𝒟_L` is finite. -/
instance cubAK_instFintype (L : ℕ) [NeZero L] : Fintype (cubAK_Vtx L) :=
  inferInstanceAs (Fintype (InfraSite L × Fin 18))

/-- The vertex `(u, α)` of `𝒟_L`. -/
def cubAK_cell (L : ℕ) (u : InfraSite L) (α : Fin 18) : cubAK_Vtx L := (u, α)

/-- The cell of a vertex of `𝒟_L`. -/
def cubAK_site {L : ℕ} (x : cubAK_Vtx L) : InfraSite L := Prod.fst (α := InfraSite L) x

/-- The label of a vertex of `𝒟_L`. -/
def cubAK_label {L : ℕ} (x : cubAK_Vtx L) : Fin 18 := Prod.snd (α := InfraSite L) x

/-- The mixed-radix key `((u₁ L + u₂) L + u₃) · 18 + α` of the vertex `(u, α)`, with the
representatives `u_i ∈ {0, …, L-1}`. Comparing keys is the lexicographic order of
`(u₁, u₂, u₃, α)` (`cubAK_lt_iff_lex`). -/
def cubAK_key (L : ℕ) (x : cubAK_Vtx L) : ℕ :=
  (((cubAK_site x 0).val * L + (cubAK_site x 1).val) * L + (cubAK_site x 2).val) * 18 +
    (cubAK_label x).val

/-- Division with remainder is unique. -/
theorem cubAK_divmod_unique {n q r q' r' : ℕ} (hr : r < n) (hr' : r' < n)
    (h : q * n + r = q' * n + r') : q = q' ∧ r = r' := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le r) hr
  have h1 := (Nat.div_mod_unique (a := q * n + r) (d := q) (c := r) hn).mpr
    ⟨by rw [Nat.mul_comm, Nat.add_comm], hr⟩
  have h2 := (Nat.div_mod_unique (a := q' * n + r') (d := q') (c := r') hn).mpr
    ⟨by rw [Nat.mul_comm, Nat.add_comm], hr'⟩
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- The key of a vertex determines the vertex. -/
theorem cubAK_key_injective (L : ℕ) [NeZero L] : Function.Injective (cubAK_key L) := by
  intro x y h
  have hv : ∀ (w : cubAK_Vtx L) (i : Fin 3), (cubAK_site w i).val < L :=
    fun w i ↦ ZMod.val_lt _
  obtain ⟨h1, h2⟩ := cubAK_divmod_unique (cubAK_label x).isLt (cubAK_label y).isLt h
  obtain ⟨h3, h4⟩ := cubAK_divmod_unique (hv x 2) (hv y 2) h1
  obtain ⟨h5, h6⟩ := cubAK_divmod_unique (hv x 1) (hv y 1) h3
  have hs : cubAK_site x = cubAK_site y := by
    funext i
    fin_cases i
    · exact ZMod.val_injective L h5
    · exact ZMod.val_injective L h6
    · exact ZMod.val_injective L h4
  exact Prod.ext hs (Fin.ext h2)

/-- The lexicographic order of `𝒟_L` (by `(u₁, u₂, u₃, α)`), as the order of the keys. -/
instance cubAK_instLinearOrder (L : ℕ) [NeZero L] : LinearOrder (cubAK_Vtx L) :=
  LinearOrder.lift' (cubAK_key L) (cubAK_key_injective L)

/-- The local edges of `𝒟_L`: the copies `{(u, α), (u, β)}` of the local edges `{α, β}`. -/
def cubAK_localSet (L : ℕ) [NeZero L] : Finset (Sym2 (cubAK_Vtx L)) :=
  (univ ×ˢ cubAK_localEdges).image fun p ↦ p.2.map (cubAK_cell L p.1)

/-- The physical intercell edge `{(u, a_i), (u + e_i, b_i)}` of direction `e_{i+1}`. -/
def cubAK_phys (L : ℕ) (u : InfraSite L) (i : Fin 3) : Sym2 (cubAK_Vtx L) :=
  s(cubAK_cell L u (cubAK_out i), cubAK_cell L (u + infraUnit L i) (cubAK_in i))

/-- The physical intercell edges of `𝒟_L`. -/
def cubAK_physSet (L : ℕ) [NeZero L] : Finset (Sym2 (cubAK_Vtx L)) :=
  (univ : Finset (InfraSite L × Fin 3)).image fun p ↦ cubAK_phys L p.1 p.2

/-- The edge set of the decorated graph `𝒟_L`. -/
def cubAK_edges (L : ℕ) [NeZero L] : Finset (Sym2 (cubAK_Vtx L)) :=
  cubAK_localSet L ∪ cubAK_physSet L

/-- The perfect matchings of the decorated graph `𝒟_L`: the perfect matchings of its vertex set
all of whose pairs are edges of `𝒟_L`. -/
def cubAK_pm (L : ℕ) [NeZero L] : Finset (Finset (Sym2 (cubAK_Vtx L))) :=
  cubAI_perfectMatchings (cubAK_edges L)

/-- The even edge subsets of the torus `T_L` (every vertex has even degree), the index set of the
even-subgraph polynomial `P_{T_L} = torusHtPoly L`. -/
def cubAK_evenSets (L : ℕ) [NeZero L] : Finset (Finset (Sym2 (InfraSite L))) :=
  (infraEdges L).powerset.filter fun S ↦ ∀ v : InfraSite L, Even (S.filter (fun e ↦ v ∈ e)).card

/-- The unsigned matrix `W_L(z)`: weight `1` on the local edges, `z` on the physical edges and
`0` elsewhere. -/
def cubAK_WL (R : Type*) [CommRing R] (L : ℕ) [NeZero L] (z : R) :
    Matrix (cubAK_Vtx L) (cubAK_Vtx L) R :=
  Matrix.of fun x y ↦
    if s(x, y) ∈ cubAK_localSet L then 1 else if s(x, y) ∈ cubAK_physSet L then z else 0

/-- The orientation signs `ε_{xy}` (used for `x < y`): `-1` if `{x, y}` is the physical edge of
direction `e_{i+1}` traversed against its orientation, i.e. `x = (y + e_i, b_i)` and
`y = (·, a_i)`; `+1` otherwise (local edges are oriented upwards, intercell edges in the positive
coordinate direction). -/
def cubAK_eps (L : ℕ) [NeZero L] (x y : cubAK_Vtx L) : ℤˣ :=
  if ∃ i : Fin 3, cubAK_label x = cubAK_in i ∧ cubAK_label y = cubAK_out i ∧
      cubAK_site x = cubAK_site y + infraUnit L i then -1 else 1

/-- The finite skew-symmetric matrix `A_L(z)` on `𝒟_L`: the signed matrix of
Definition `mod:def-matchings` attached to `W_L(z)` and the orientation `cubAK_eps`. -/
def cubAK_AL (R : Type*) [CommRing R] (L : ℕ) [NeZero L] (z : R) :
    Matrix (cubAK_Vtx L) (cubAK_Vtx L) R :=
  cubAI_signMat (cubAK_WL R L z) (cubAK_eps L)

/-- The Green function `G_L = A_L(z)⁻¹` of the decorated torus over `ℤ⟦z⟧`. -/
noncomputable def cubAK_GL (L : ℕ) [NeZero L] :
    Matrix (cubAK_Vtx L) (cubAK_Vtx L) (PowerSeries ℤ) :=
  (cubAK_AL (PowerSeries ℤ) L PowerSeries.X)⁻¹

/-! ### Objects of the proof of Lemma `mod:lem-bijection` -/

/-- The reference matching of `𝒟_L`: the union of the nine reference pairs of every cell. -/
def cubAK_refMatching (L : ℕ) [NeZero L] : Finset (Sym2 (cubAK_Vtx L)) :=
  (univ ×ˢ cubAK_refEdges).image fun p ↦ p.2.map (cubAK_cell L p.1)

/-- The active original edges of a set `M` of edges of `𝒟_L`: the torus edges `{u, u + e_i}`
whose intercell edge `cubAK_phys L u i` lies in `M`. -/
def cubAK_active (L : ℕ) [NeZero L] (M : Finset (Sym2 (cubAK_Vtx L))) :
    Finset (Sym2 (InfraSite L)) :=
  ((univ : Finset (InfraSite L × Fin 3)).filter fun p ↦ cubAK_phys L p.1 p.2 ∈ M).image
    fun p ↦ s(p.1, p.1 + infraUnit L p.2)

/-- Whether the label `α` is free inside its triangle (not matched outside the triangle) when
the set of active stubs is `F`: with `a₁, …, a₆` the activity of the stubs `1, 3, 5, 7, 9, 11`,
the ports `0, 2, 4, 6, 8, 10` are free iff their stub is active, and the auxiliary labels are
free iff the auxiliary bits `b₁ = a₁ + a₂` (labels `12, 13`), `b₂ = a₁ + a₂ + a₃` (`14, 15`),
`b₃ = a₁ + a₂ + a₃ + a₄` (`16, 17`) are set (proof of Lemma `mod:lem-bijection`). Stubs are
never free inside a triangle. -/
def cubAK_tfree (F : Finset (Fin 18)) (α : Fin 18) : Bool :=
  if α = 0 then decide ((1 : Fin 18) ∈ F)
  else if α = 2 then decide ((3 : Fin 18) ∈ F)
  else if α = 4 then decide ((5 : Fin 18) ∈ F)
  else if α = 6 then decide ((7 : Fin 18) ∈ F)
  else if α = 8 then decide ((9 : Fin 18) ∈ F)
  else if α = 10 then decide ((11 : Fin 18) ∈ F)
  else if α = 12 ∨ α = 13 then xor (decide ((1 : Fin 18) ∈ F)) (decide ((3 : Fin 18) ∈ F))
  else if α = 14 ∨ α = 15 then
    xor (xor (decide ((1 : Fin 18) ∈ F)) (decide ((3 : Fin 18) ∈ F)))
      (decide ((5 : Fin 18) ∈ F))
  else if α = 16 ∨ α = 17 then
    xor (xor (xor (decide ((1 : Fin 18) ∈ F)) (decide ((3 : Fin 18) ∈ F)))
      (decide ((5 : Fin 18) ∈ F))) (decide ((7 : Fin 18) ∈ F))
  else false

/-- The local matching of a cell whose set of active stubs is `F`: the reference pairs with no
endpoint free inside a triangle, and the triangle edges joining two free labels. -/
def cubAK_localMatch (F : Finset (Fin 18)) : Finset (Sym2 (Fin 18)) :=
  cubAK_localEdges.filter fun e ↦
    (e ∈ cubAK_refEdges ∧ ∀ α : Fin 18, α ∈ e → cubAK_tfree F α = false) ∨
      (e ∈ cubAK_triEdges ∧ ∀ α : Fin 18, α ∈ e → cubAK_tfree F α = true)

/-! ### The Laurent symbol and the Green coefficients -/

/-- The Laurent polynomial ring `Λ = ℤ[X₁^{±1}, X₂^{±1}, X₃^{±1}]`, the monomial `X^r` being
`AddMonoidAlgebra.single r 1` for `r ∈ ℤ³`. -/
abbrev cubAK_Lau : Type := AddMonoidAlgebra ℤ (Fin 3 → ℤ)

/-- The Laurent monomial `X^r = X₁^{r₁} X₂^{r₂} X₃^{r₃}`. -/
noncomputable def cubAK_mono (r : Fin 3 → ℤ) : cubAK_Lau := AddMonoidAlgebra.single r 1

/-- The coordinate vector `e_{i+1} ∈ ℤ³`. -/
def cubAK_unit (i : Fin 3) : Fin 3 → ℤ := Pi.single i 1

/-- The intercell part `∑_i (X_i E_{a_i b_i} - X_i⁻¹ E_{b_i a_i})` of the symbol. -/
noncomputable def cubAK_A1 : Matrix (Fin 18) (Fin 18) cubAK_Lau :=
  ∑ i : Fin 3, (Matrix.single (cubAK_out i) (cubAK_in i) (cubAK_mono (cubAK_unit i)) -
    Matrix.single (cubAK_in i) (cubAK_out i) (cubAK_mono (-cubAK_unit i)))

/-- The Laurent symbol `𝒜(z, X) = A₀ + z ∑_i (X_i E_{a_i b_i} - X_i⁻¹ E_{b_i a_i})`
(equation `mod:eq-symbol`), a matrix over `Λ⟦z⟧`. -/
noncomputable def cubAK_symbol : Matrix (Fin 18) (Fin 18) (PowerSeries cubAK_Lau) :=
  cubAK_A0 (PowerSeries cubAK_Lau) +
    (PowerSeries.X : PowerSeries cubAK_Lau) • cubAK_A1.map PowerSeries.C

/-- The inversion `X ↦ X⁻¹` of the Laurent polynomial ring. -/
noncomputable def cubAK_inv : cubAK_Lau →+* cubAK_Lau :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (negAddMonoidHom : (Fin 3 → ℤ) →+ (Fin 3 → ℤ))

/-- The inverse `𝒢(z, X) = 𝒜(z, X)⁻¹` of the Laurent symbol over `Λ⟦z⟧`. -/
noncomputable def cubAK_G : Matrix (Fin 18) (Fin 18) (PowerSeries cubAK_Lau) :=
  cubAK_symbol⁻¹

/-- The Green coefficients `g(r; k)`: the `18 × 18` integer matrix of the coefficients of
`z^k X^r` in `𝒢(z, X)`. -/
noncomputable def cubAK_g (r : Fin 3 → ℤ) (k : ℕ) : Matrix (Fin 18) (Fin 18) ℤ :=
  Matrix.of fun α β ↦ (PowerSeries.coeff k (cubAK_G α β)).coeff r

/-! ### The ordinary Green matrix -/

/-- The polynomial matrix `Â(z, X) = 𝒜(z X₁X₂X₃, X)` over `ℤ[z, X₁, X₂, X₃]` (variable `0` is
`z`, variable `i.succ` is `X_{i+1}`): its entry `(a_i, b_i)` is `z X₁X₂X₃ · X_i`, its entry
`(b_i, a_i)` is `-z X₁X₂X₃ / X_i`, and the other entries are those of `A₀`. -/
noncomputable def cubAK_Ahat : Matrix (Fin 18) (Fin 18) (MvPolynomial (Fin 4) ℤ) :=
  cubAK_A0 (MvPolynomial (Fin 4) ℤ) +
    ∑ i : Fin 3,
      (Matrix.single (cubAK_out i) (cubAK_in i)
          (MvPolynomial.X 0 * (∏ j : Fin 3, MvPolynomial.X j.succ) * MvPolynomial.X i.succ) -
        Matrix.single (cubAK_in i) (cubAK_out i)
          (MvPolynomial.X 0 * ∏ j ∈ univ.erase i, MvPolynomial.X j.succ))

/-- The substitution `z ↦ z X₁X₂X₃` on a series `F = ∑_k ∑_r f(r; k) z^k X^r` over `Λ⟦z⟧`: the
coefficient of `z^k X₁^{m₁} X₂^{m₂} X₃^{m₃}` of `cubAK_shift F` is `f(m - (k, k, k); k)`. On the
series whose `z^k`-coefficient is supported in `r_i ≥ -k` this is the ring substitution
`F(z, X) ↦ F(z X₁X₂X₃, X)`. -/
noncomputable def cubAK_shift (F : PowerSeries cubAK_Lau) : MvPowerSeries (Fin 4) ℤ :=
  fun n ↦ (PowerSeries.coeff (n 0) F).coeff fun i ↦ (n i.succ : ℤ) - n 0

/-- The ordinary Green matrix `Ĝ(z, X) = 𝒢(z X₁X₂X₃, X)` (equation `mod:eq-ordinary-green`). -/
noncomputable def cubAK_Ghat : Matrix (Fin 18) (Fin 18) (MvPowerSeries (Fin 4) ℤ) :=
  cubAK_G.map cubAK_shift

end Ising3D

import Ising.PaperII.Automata.GreenFunctions.Pf

/-!
# Stage ExAL (local gadget): definitions of the seven-port matching representation

Subsection `field:app-matching` of `cubic_ising_onsager.tex` (tex l.4014-4031) decorates the cubic
torus `T_L = (ℤ/L)³` (`InfraSite L`, edges `infraEdges L`) by a gadget with twenty-two local
vertices per cell; it extends the eighteen-vertex gadget of stage AK (`cubAK_*`) by a seventh
port, the field port.

* The gadget: labels `Fin 22`; the seven port/stub pairs `(0,1), (2,3), …, (12,13)` and the four
  auxiliary pairs `(14,15), …, (20,21)` (`exAL_refPair`); the five triangles `exAL_triangle`; the
  twenty-six local edges `exAL_localEdges`; the physical stubs `exAL_out i = 1, 3, 5` (the paper's
  `a_i`) and `exAL_in i = 7, 9, 11` (the paper's `b_i`), `i : Fin 3` standing for the direction
  `e_{i+1}`; the field stub is the label `13`; `exAL_stubs = {1, 3, 5, 7, 9, 11, 13}`.
* The decorated graph: vertices `exAL_Vtx L = InfraSite L × Fin 22`, ordered lexicographically by
  `(u₁, u₂, u₃, α)` with `u_i ∈ {0, …, L-1}` (the order of the mixed-radix key `exAL_key`; the
  cells are ordered by `exAL_ckey`); local edges `exAL_localSet L`, physical edges
  `exAL_phys L u i = {(u, a_i), (u + e_i, b_i)}` (`exAL_physSet L`), field edges
  `exAL_fld L u w = {(u, 13), (w, 13)}` for `u ≠ w` (`exAL_fieldSet L`), all edges `exAL_edges L`.
* The unsigned matrix `exAL_WL R L v q` (weight `1` on local, `v` on physical, `q` on field
  edges), the orientation signs `exAL_eps` (local edges by increasing label, physical edges in
  the positive coordinate directions, field edges by increasing lexicographic cell order), the
  skew matrix `A_L = exAL_AL R L v q`, and the `22 × 22` local matrix `A₀ = exAL_A0`. The weights
  `v, q` are elements of any commutative ring; the paper's matrices over `ℤ[v, q]` are
  `exAL_W L` and `exAL_A L` (`MvPolynomial (Fin 2) ℤ`, variable `0` is `v`, variable `1` is `q`).
* The multiplicity `d_k = (2k-1)!!` (`exAL_dfact`), the odd vertices `∂A` of a set `A` of torus
  edges (`exAL_odd`), and the unsigned matching polynomial
  `P̃_L(v, q) = ∑_A d_{|∂A|/2} v^{|A|} q^{|∂A|/2}` (`exAL_Ptilde`, equation `field:haf`).
* Proof objects: the active torus edges `exAL_active L M` and the field part
  `exAL_fieldPart L M` of a matching, the field stubs `exAL_fstubs L T` of a set of cells, the
  reference matching `exAL_refMatching L`, and the local matching `exAL_localMatch F` determined
  by a set `F` of active stubs.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### The cell gadget -/

/-- The five triangles `(0, 2, 14)`, `(4, 15, 16)`, `(6, 17, 18)`, `(8, 19, 20)`, `(10, 12, 21)`
of the seven-port gadget (tex l.4020-4023). -/
def exAL_triangle : Fin 5 → Fin 22 × Fin 22 × Fin 22 :=
  ![(0, 2, 14), (4, 15, 16), (6, 17, 18), (8, 19, 20), (10, 12, 21)]

/-- The eleven consecutive pairs: the seven port/stub pairs `(0,1), (2,3), …, (12,13)` and the
four auxiliary pairs `(14,15), (16,17), (18,19), (20,21)` (tex l.4016-4019). -/
def exAL_refPair : Fin 11 → Fin 22 × Fin 22 :=
  ![(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15), (16, 17), (18, 19),
    (20, 21)]

/-- The fifteen edges of the five triangles. -/
def exAL_triEdges : Finset (Sym2 (Fin 22)) :=
  univ.biUnion fun j ↦
    {s((exAL_triangle j).1, (exAL_triangle j).2.1),
      s((exAL_triangle j).1, (exAL_triangle j).2.2),
      s((exAL_triangle j).2.1, (exAL_triangle j).2.2)}

/-- The eleven pair edges (port/stub pairs and auxiliary pairs). -/
def exAL_refEdges : Finset (Sym2 (Fin 22)) :=
  univ.image fun j ↦ s((exAL_refPair j).1, (exAL_refPair j).2)

/-- The twenty-six local edges of a cell: the triangle edges and the pair edges. -/
def exAL_localEdges : Finset (Sym2 (Fin 22)) :=
  exAL_triEdges ∪ exAL_refEdges

/-- The outgoing physical stub `a_i ∈ {1, 3, 5}` of direction `e_{i+1}` (`i : Fin 3`). -/
def exAL_out : Fin 3 → Fin 22 := ![1, 3, 5]

/-- The incoming physical stub `b_i ∈ {7, 9, 11}` of direction `e_{i+1}` (`i : Fin 3`). -/
def exAL_in : Fin 3 → Fin 22 := ![7, 9, 11]

/-- The seven stub labels: the six physical stubs `1, 3, 5, 7, 9, 11` and the field stub `13`. -/
def exAL_stubs : Finset (Fin 22) :=
  univ.image exAL_out ∪ univ.image exAL_in ∪ {13}

/-- The skew-symmetric `22 × 22` matrix `A₀` over a commutative ring (the local matrix at
`v = q = 0`): its entries above the diagonal are `1` on the twenty-six local edges and `0`
elsewhere (local edges are oriented by increasing label). -/
def exAL_A0 (R : Type*) [CommRing R] : Matrix (Fin 22) (Fin 22) R :=
  Matrix.of fun α β ↦ if s(α, β) ∈ exAL_localEdges then (if α < β then 1 else -1) else 0

/-! ### The decorated graph -/

/-- The vertices `(u, α)` of the decorated graph: a cell `u` of the torus and a label. -/
def exAL_Vtx (L : ℕ) : Type := InfraSite L × Fin 22

/-- The vertex set of the decorated graph is finite. -/
instance exAL_instFintype (L : ℕ) [NeZero L] : Fintype (exAL_Vtx L) :=
  inferInstanceAs (Fintype (InfraSite L × Fin 22))

/-- The vertex `(u, α)` of the decorated graph. -/
def exAL_cell (L : ℕ) (u : InfraSite L) (α : Fin 22) : exAL_Vtx L := (u, α)

/-- The cell of a vertex of the decorated graph. -/
def exAL_site {L : ℕ} (x : exAL_Vtx L) : InfraSite L := Prod.fst (α := InfraSite L) x

/-- The label of a vertex of the decorated graph. -/
def exAL_label {L : ℕ} (x : exAL_Vtx L) : Fin 22 := Prod.snd (α := InfraSite L) x

/-- The mixed-radix key `(u₁ L + u₂) L + u₃` of the cell `u`, with the representatives
`u_i ∈ {0, …, L-1}`. Comparing keys is the lexicographic order of the cells. -/
def exAL_ckey (L : ℕ) (u : InfraSite L) : ℕ :=
  ((u 0).val * L + (u 1).val) * L + (u 2).val

/-- The mixed-radix key `((u₁ L + u₂) L + u₃) · 22 + α` of the vertex `(u, α)`. Comparing keys
is the lexicographic order of `(u₁, u₂, u₃, α)` (`exAL_lt_iff_lex`). -/
def exAL_key (L : ℕ) (x : exAL_Vtx L) : ℕ :=
  exAL_ckey L (exAL_site x) * 22 + (exAL_label x).val

/-- The key of a cell determines the cell. -/
theorem exAL_ckey_injective (L : ℕ) [NeZero L] : Function.Injective (exAL_ckey L) := by
  intro u w h
  have hv : ∀ (z : InfraSite L) (i : Fin 3), (z i).val < L := fun z i ↦ ZMod.val_lt _
  obtain ⟨h3, h4⟩ := cubAK_divmod_unique (hv u 2) (hv w 2) h
  obtain ⟨h5, h6⟩ := cubAK_divmod_unique (hv u 1) (hv w 1) h3
  funext i
  fin_cases i
  · exact ZMod.val_injective L h5
  · exact ZMod.val_injective L h6
  · exact ZMod.val_injective L h4

/-- The key of a vertex determines the vertex. -/
theorem exAL_key_injective (L : ℕ) [NeZero L] : Function.Injective (exAL_key L) := by
  intro x y h
  obtain ⟨h1, h2⟩ := cubAK_divmod_unique (exAL_label x).isLt (exAL_label y).isLt h
  exact Prod.ext (exAL_ckey_injective L h1) (Fin.ext h2)

/-- The lexicographic order of the decorated graph (by `(u₁, u₂, u₃, α)`), as the order of the
keys. -/
instance exAL_instLinearOrder (L : ℕ) [NeZero L] : LinearOrder (exAL_Vtx L) :=
  LinearOrder.lift' (exAL_key L) (exAL_key_injective L)

/-- The local edges of the decorated graph: the copies `{(u, α), (u, β)}` of the local edges
`{α, β}` of the gadget. -/
def exAL_localSet (L : ℕ) [NeZero L] : Finset (Sym2 (exAL_Vtx L)) :=
  (univ ×ˢ exAL_localEdges).image fun p ↦ p.2.map (exAL_cell L p.1)

/-- The physical intercell edge `{(u, a_i), (u + e_i, b_i)}` of direction `e_{i+1}`. -/
def exAL_phys (L : ℕ) (u : InfraSite L) (i : Fin 3) : Sym2 (exAL_Vtx L) :=
  s(exAL_cell L u (exAL_out i), exAL_cell L (u + infraUnit L i) (exAL_in i))

/-- The physical intercell edges of the decorated graph. -/
def exAL_physSet (L : ℕ) [NeZero L] : Finset (Sym2 (exAL_Vtx L)) :=
  (univ : Finset (InfraSite L × Fin 3)).image fun p ↦ exAL_phys L p.1 p.2

/-- The pair `{(u, 13), (w, 13)}` of the field stubs of the cells `u` and `w` (a field edge when
`u ≠ w`). -/
def exAL_fld (L : ℕ) (u w : InfraSite L) : Sym2 (exAL_Vtx L) :=
  s(exAL_cell L u 13, exAL_cell L w 13)

/-- The field edges of the decorated graph: the field stub `13` of every cell is joined to the
field stub of every other cell (tex l.4024). -/
def exAL_fieldSet (L : ℕ) [NeZero L] : Finset (Sym2 (exAL_Vtx L)) :=
  ((univ : Finset (InfraSite L × InfraSite L)).filter fun p ↦ p.1 ≠ p.2).image
    fun p ↦ exAL_fld L p.1 p.2

/-- The edge set of the decorated graph: local, physical and field edges. -/
def exAL_edges (L : ℕ) [NeZero L] : Finset (Sym2 (exAL_Vtx L)) :=
  exAL_localSet L ∪ exAL_physSet L ∪ exAL_fieldSet L

/-- The perfect matchings of the decorated graph: the perfect matchings of its vertex set all of
whose pairs are edges of the decorated graph. -/
def exAL_pm (L : ℕ) [NeZero L] : Finset (Finset (Sym2 (exAL_Vtx L))) :=
  cubAI_perfectMatchings (exAL_edges L)

/-- The unsigned matrix `W_L(v, q)`: weight `1` on the local edges, `v` on the physical edges,
`q` on the field edges and `0` elsewhere (tex l.4024). -/
def exAL_WL (R : Type*) [CommRing R] (L : ℕ) [NeZero L] (v q : R) :
    Matrix (exAL_Vtx L) (exAL_Vtx L) R :=
  Matrix.of fun x y ↦
    if s(x, y) ∈ exAL_localSet L then 1
    else if s(x, y) ∈ exAL_physSet L then v
    else if s(x, y) ∈ exAL_fieldSet L then q else 0

/-- The orientation signs `ε_{xy}` (used for `x < y`): `-1` if `{x, y}` is the physical edge of
direction `e_{i+1}` traversed against its orientation, i.e. `x = (y + e_i, b_i)` and
`y = (·, a_i)`; `+1` otherwise. Thus local edges are oriented by increasing label, physical edges
in the positive coordinate directions, and field edges by increasing lexicographic cell order
(tex l.4031). -/
def exAL_eps (L : ℕ) [NeZero L] (x y : exAL_Vtx L) : ℤˣ :=
  if ∃ i : Fin 3, exAL_label x = exAL_in i ∧ exAL_label y = exAL_out i ∧
      exAL_site x = exAL_site y + infraUnit L i then -1 else 1

/-- The full skew matrix `A_L(v, q)` on the decorated torus (tex l.4031): the signed matrix of
Definition `mod:def-matchings` attached to `W_L(v, q)` and the orientation `exAL_eps`, for
weights `v, q` in any commutative ring. -/
def exAL_AL (R : Type*) [CommRing R] (L : ℕ) [NeZero L] (v q : R) :
    Matrix (exAL_Vtx L) (exAL_Vtx L) R :=
  cubAI_signMat (exAL_WL R L v q) (exAL_eps L)

/-- The unsigned matrix `W_L` over `ℤ[v, q]` (`MvPolynomial (Fin 2) ℤ`, variable `0` is `v` and
variable `1` is `q`). -/
noncomputable def exAL_W (L : ℕ) [NeZero L] :
    Matrix (exAL_Vtx L) (exAL_Vtx L) (MvPolynomial (Fin 2) ℤ) :=
  exAL_WL (MvPolynomial (Fin 2) ℤ) L (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- The full skew matrix `A_L` of the paper over `ℤ[v, q]` (`MvPolynomial (Fin 2) ℤ`, variable
`0` is `v` and variable `1` is `q`). -/
noncomputable def exAL_A (L : ℕ) [NeZero L] :
    Matrix (exAL_Vtx L) (exAL_Vtx L) (MvPolynomial (Fin 2) ℤ) :=
  exAL_AL (MvPolynomial (Fin 2) ℤ) L (MvPolynomial.X 0) (MvPolynomial.X 1)

/-! ### The matching polynomial -/

/-- The multiplicity `d_k = (2k-1)!!`, the number of pairings of `2k` points, with `d_0 = 1`
(tex l.4027). -/
def exAL_dfact (k : ℕ) : ℕ := Nat.doubleFactorial (2 * k - 1)

/-- The odd vertices `∂A` of a set `A` of torus edges: the sites lying in an odd number of
elements of `A`. -/
def exAL_odd (L : ℕ) [NeZero L] (A : Finset (Sym2 (InfraSite L))) : Finset (InfraSite L) :=
  univ.filter fun x ↦ Odd (A.filter fun e ↦ x ∈ e).card

/-- The unsigned matching polynomial `P̃_L(v, q) = ∑_A d_{|∂A|/2} v^{|A|} q^{|∂A|/2}`
(equation `field:haf`, tex l.4028-4030), the sum running over all sets `A` of torus edges;
variable `0` is `v` and variable `1` is `q`. -/
noncomputable def exAL_Ptilde (L : ℕ) [NeZero L] : MvPolynomial (Fin 2) ℤ :=
  ∑ A ∈ (infraEdges L).powerset,
    MvPolynomial.C ((exAL_dfact ((exAL_odd L A).card / 2) : ℕ) : ℤ) *
      MvPolynomial.X 0 ^ A.card * MvPolynomial.X 1 ^ ((exAL_odd L A).card / 2)

/-! ### Objects of the proof -/

/-- The reference matching of the decorated graph: the eleven consecutive pairs of every cell. -/
def exAL_refMatching (L : ℕ) [NeZero L] : Finset (Sym2 (exAL_Vtx L)) :=
  (univ ×ˢ exAL_refEdges).image fun p ↦ p.2.map (exAL_cell L p.1)

/-- The active torus edges of a set `M` of edges of the decorated graph: the torus edges
`{u, u + e_i}` whose physical edge `exAL_phys L u i` lies in `M`. -/
def exAL_active (L : ℕ) [NeZero L] (M : Finset (Sym2 (exAL_Vtx L))) :
    Finset (Sym2 (InfraSite L)) :=
  ((univ : Finset (InfraSite L × Fin 3)).filter fun p ↦ exAL_phys L p.1 p.2 ∈ M).image
    fun p ↦ s(p.1, p.1 + infraUnit L p.2)

/-- The field part of a set `M` of edges of the decorated graph: its field edges. -/
def exAL_fieldPart (L : ℕ) [NeZero L] (M : Finset (Sym2 (exAL_Vtx L))) :
    Finset (Sym2 (exAL_Vtx L)) :=
  M.filter fun e ↦ e ∈ exAL_fieldSet L

/-- The field stubs `(u, 13)` of the cells `u` of a set `T`. -/
def exAL_fstubs (L : ℕ) [NeZero L] (T : Finset (InfraSite L)) : Finset (exAL_Vtx L) :=
  T.image fun u ↦ exAL_cell L u 13

/-- Whether the label `α` is free inside its triangle (not matched outside the triangle) when
the set of active stubs is `F`: with `a₁, a₃, …, a₁₃` the activity of the stubs
`1, 3, 5, 7, 9, 11, 13`, the ports `0, 2, …, 12` are free iff their stub is active, and the
auxiliary labels are free iff the auxiliary bits `b₁ = a₁ + a₃` (labels `14, 15`),
`b₂ = b₁ + a₅` (`16, 17`), `b₃ = b₂ + a₇` (`18, 19`), `b₄ = b₃ + a₉` (`20, 21`) are set
(tex l.4026). Stubs are never free inside a triangle. -/
def exAL_tfree (F : Finset (Fin 22)) (α : Fin 22) : Bool :=
  if α = 0 then decide ((1 : Fin 22) ∈ F)
  else if α = 2 then decide ((3 : Fin 22) ∈ F)
  else if α = 4 then decide ((5 : Fin 22) ∈ F)
  else if α = 6 then decide ((7 : Fin 22) ∈ F)
  else if α = 8 then decide ((9 : Fin 22) ∈ F)
  else if α = 10 then decide ((11 : Fin 22) ∈ F)
  else if α = 12 then decide ((13 : Fin 22) ∈ F)
  else if α = 14 ∨ α = 15 then xor (decide ((1 : Fin 22) ∈ F)) (decide ((3 : Fin 22) ∈ F))
  else if α = 16 ∨ α = 17 then
    xor (xor (decide ((1 : Fin 22) ∈ F)) (decide ((3 : Fin 22) ∈ F)))
      (decide ((5 : Fin 22) ∈ F))
  else if α = 18 ∨ α = 19 then
    xor (xor (xor (decide ((1 : Fin 22) ∈ F)) (decide ((3 : Fin 22) ∈ F)))
      (decide ((5 : Fin 22) ∈ F))) (decide ((7 : Fin 22) ∈ F))
  else if α = 20 ∨ α = 21 then
    xor (xor (xor (xor (decide ((1 : Fin 22) ∈ F)) (decide ((3 : Fin 22) ∈ F)))
      (decide ((5 : Fin 22) ∈ F))) (decide ((7 : Fin 22) ∈ F))) (decide ((9 : Fin 22) ∈ F))
  else false

/-- The local completion of a cell whose set of active stubs is `F`: the pair edges with no
endpoint free inside a triangle, and the triangle edges joining two free labels. -/
def exAL_localMatch (F : Finset (Fin 22)) : Finset (Sym2 (Fin 22)) :=
  exAL_localEdges.filter fun e ↦
    (e ∈ exAL_refEdges ∧ ∀ α : Fin 22, α ∈ e → exAL_tfree F α = false) ∨
      (e ∈ exAL_triEdges ∧ ∀ α : Fin 22, α ∈ e → exAL_tfree F α = true)

end Ising3D

import Ising.Shared.Pressure.Coercivity.Calculus

/-!
# Curvature floors: the bipartite structure of the lattice

The simple cubic lattice is bipartite by the parity of the coordinate sum. For a finite region
`Λ`, a parity `p` and weights `u : Fin 3 → ℝ`, the field at a site `i` of parity `p` is
`coerc_field Λ p u i = Σ_{b ∋ i} u_{d(b)} σ_{other end of b}`; it depends only on the spins of
the other parity, and `Σ_b u_{d(b)} σ_b = Σ_{i of parity p} σ_i · field_i`.

Main results:

* `coerc_lattice_condVar`: the conditional variance inequality of `CoercCalculus.lean` for the
  zero-field anisotropic Gibbs state of `Λ`, conditioning on either sublattice;
* `coerc_abs_field_le`: for nonnegative couplings, `|field_i| ≤ 2 Σ_d K_d`;
* `coerc_gibbs_prod_spin_nonneg`: the first Griffiths inequality for anisotropic nonnegative
  couplings (from the graph version of the library);
* `coerc_gibbs_field_sq_ge`, `coerc_gibbs_field_sq_ge_signed`: lower bounds for the second
  moment of a field, by GKS (nonnegative weights) and by a second conditioning (any weights).
-/

open Filter Topology

namespace Ising3D

noncomputable section

/-- The parity of a site: `true` when the coordinate sum is even. -/
def coerc_par (x : Site) : Bool := decide (Even (x 0 + x 1 + x 2))

/-- The sites of `Λ` of parity `p`. -/
def coerc_side (Λ : Finset Site) (p : Bool) : Finset Site := Λ.filter fun x ↦ coerc_par x = p

/-- The end of parity `p` of the bond `b`. -/
def coerc_end (p : Bool) (b : Bond) : Site :=
  if coerc_par b.1 = p then b.1 else b.1 + unitVec b.2

/-- The bonds of `Λ` whose end of parity `p` is `i`. -/
def coerc_star (Λ : Finset Site) (p : Bool) (i : Site) : Finset Bond :=
  (bonds Λ).filter fun b ↦ coerc_end p b = i

/-- The field at the site `i` of parity `p` with weights `u`:
`Σ_{b ∋ i} u_{d(b)} σ_{other end of b}`. -/
def coerc_field (Λ : Finset Site) (p : Bool) (u : Fin 3 → ℝ) (i : Site) (S : Finset Site) : ℝ :=
  ∑ b ∈ coerc_star Λ p i, u b.2 * spin S (coerc_end (!p) b)

/-- A nearest-neighbour step changes the parity. -/
theorem coerc_par_add_unitVec (x : Site) (d : Fin 3) :
    coerc_par (x + unitVec d) = !coerc_par x := by
  have h : (x + unitVec d) 0 + (x + unitVec d) 1 + (x + unitVec d) 2 =
      x 0 + x 1 + x 2 + 1 := by
    fin_cases d <;> simp [unitVec] <;> ring
  simp only [coerc_par, h, Int.even_add_one]
  by_cases hx : Even (x 0 + x 1 + x 2) <;> simp [hx]

/-- The two ends of a bond, sorted by parity. -/
theorem coerc_end_pair (p : Bool) (b : Bond) :
    (coerc_end p b = b.1 ∧ coerc_end (!p) b = b.1 + unitVec b.2) ∨
      (coerc_end p b = b.1 + unitVec b.2 ∧ coerc_end (!p) b = b.1) := by
  unfold coerc_end
  by_cases h : coerc_par b.1 = p
  · left
    have h' : coerc_par b.1 ≠ !p := by
      rw [h]
      cases p <;> simp
    exact ⟨by simp [h], by simp [h']⟩
  · right
    have h' : coerc_par b.1 = !p := by
      cases hp : coerc_par b.1 <;> cases p <;> simp_all
    exact ⟨by simp [h], by simp [h']⟩

/-- The end of parity `p` has parity `p`. -/
theorem coerc_par_end (p : Bool) (b : Bond) : coerc_par (coerc_end p b) = p := by
  unfold coerc_end
  split_ifs with h
  · exact h
  · rw [coerc_par_add_unitVec]
    cases hp : coerc_par b.1 <;> cases p <;> simp_all

/-- The spin product across a bond is the product of the spins at its two ends. -/
theorem coerc_bondSpin_eq (p : Bool) (b : Bond) (S : Finset Site) :
    bondSpin b S = spin S (coerc_end p b) * spin S (coerc_end (!p) b) := by
  rcases coerc_end_pair p b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, bondSpin]
  exact mul_comm _ _

/-- The two ends of a bond, as an unordered pair. -/
theorem coerc_sym2_end (p : Bool) (b : Bond) :
    s(coerc_end p b, coerc_end (!p) b) = s(b.1, b.1 + unitVec b.2) := by
  rcases coerc_end_pair p b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact Sym2.eq_swap

/-- The end of parity `p` of a bond of `Λ` lies in the sublattice of parity `p`. -/
theorem coerc_end_mem {Λ : Finset Site} {b : Bond} (hb : b ∈ bonds Λ) (p : Bool) :
    coerc_end p b ∈ coerc_side Λ p := by
  rw [mem_bonds_iff] at hb
  refine Finset.mem_filter.2 ⟨?_, coerc_par_end p b⟩
  rcases coerc_end_pair p b with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
  exacts [hb.1, hb.2]

/-- The two sublattices cover the region. -/
theorem coerc_side_union (Λ : Finset Site) (p : Bool) :
    coerc_side Λ p ∪ coerc_side Λ (!p) = Λ := by
  ext x
  simp only [coerc_side, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hx
    by_cases h : coerc_par x = p
    · exact Or.inl ⟨hx, h⟩
    · right
      refine ⟨hx, ?_⟩
      cases hp : coerc_par x <;> cases p <;> simp_all

/-- The two sublattices are disjoint. -/
theorem coerc_side_disjoint (Λ : Finset Site) (p : Bool) :
    Disjoint (coerc_side Λ p) (coerc_side Λ (!p)) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  have a := (Finset.mem_filter.1 h1).2
  have b := (Finset.mem_filter.1 h2).2
  rw [a] at b
  cases p <;> simp at b

/-- A sublattice is contained in the region. -/
theorem coerc_side_subset (Λ : Finset Site) (p : Bool) : coerc_side Λ p ⊆ Λ :=
  Finset.filter_subset _ _

/-- On a site of parity `p`, the spin of `X ∪ T` is that of `X` when `T` has the other
parity. -/
theorem coerc_spin_union_left {Λ : Finset Site} {p : Bool} {X T : Finset Site}
    (hT : T ⊆ coerc_side Λ (!p)) {i : Site} (hi : coerc_par i = p) :
    spin (X ∪ T) i = spin X i := by
  have hiT : i ∉ T := fun h ↦ by
    have h' := (Finset.mem_filter.1 (hT h)).2
    rw [hi] at h'
    cases p <;> simp at h'
  simp [spin, hiT]

/-- On a site of the other parity, the spin of `X ∪ T` is that of `T` when `X` has parity
`p`. -/
theorem coerc_spin_union_right {Λ : Finset Site} {p : Bool} {X T : Finset Site}
    (hX : X ⊆ coerc_side Λ p) {y : Site} (hy : coerc_par y = !p) :
    spin (X ∪ T) y = spin T y := by
  have hyX : y ∉ X := fun h ↦ by
    have h' := (Finset.mem_filter.1 (hX h)).2
    rw [hy] at h'
    cases p <;> simp at h'
  simp [spin, hyX]

/-- The field at a site of parity `p` depends only on the spins of the other parity. -/
theorem coerc_field_union (Λ : Finset Site) (p : Bool) (u : Fin 3 → ℝ) (i : Site)
    {X T : Finset Site} (hX : X ⊆ coerc_side Λ p) :
    coerc_field Λ p u i (X ∪ T) = coerc_field Λ p u i T := by
  unfold coerc_field
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [coerc_spin_union_right hX (coerc_par_end (!p) b)]

/-- A sum over the bonds, organised by the end of parity `p`. -/
theorem coerc_sum_side_sum_star (Λ : Finset Site) (p : Bool) (F : Bond → ℝ) :
    ∑ i ∈ coerc_side Λ p, ∑ b ∈ coerc_star Λ p i, F b = ∑ b ∈ bonds Λ, F b :=
  Finset.sum_fiberwise_of_maps_to (fun _ hb ↦ coerc_end_mem hb p) F

/-- The weighted energy is `Σ_{i of parity p} σ_i · field_i`. -/
theorem coerc_wEnergy_eq_sum_side (Λ : Finset Site) (p : Bool) (u : Fin 3 → ℝ)
    (S : Finset Site) :
    coerc_wEnergy Λ u S = ∑ i ∈ coerc_side Λ p, spin S i * coerc_field Λ p u i S := by
  unfold coerc_wEnergy coerc_field
  rw [← coerc_sum_side_sum_star Λ p]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [coerc_bondSpin_eq p b S, (Finset.mem_filter.1 hb).2]
  ring

/-- The field with constant weights `K` is `K` times the field with unit weights. -/
theorem coerc_field_const (Λ : Finset Site) (p : Bool) (K : ℝ) (i : Site) (S : Finset Site) :
    coerc_field Λ p (fun _ ↦ K) i S = K * coerc_field Λ p (fun _ ↦ 1) i S := by
  simp only [coerc_field, Finset.mul_sum, one_mul]

/-- **Conditional variance on the lattice.** In the zero-field Gibbs state of `Λ` with
couplings `K`, an observable `C = Σ_{j of parity p} σ_j g_j`, the `g_j` depending only on the
spins of the other parity, satisfies `⟨C⟩ = ⟨Σ_j g_j tanh(field_j)⟩` and
`⟨Σ_j g_j² sech²(field_j)⟩ ≤ Var(C)`, the fields being those of the couplings `K`. -/
theorem coerc_lattice_condVar (Λ : Finset Site) (K : Fin 3 → ℝ) (p : Bool)
    (C : Finset Site → ℝ) (g : Site → Finset Site → ℝ)
    (hg : ∀ X ∈ (coerc_side Λ p).powerset, ∀ T ∈ (coerc_side Λ (!p)).powerset,
      ∀ j ∈ coerc_side Λ p, g j (X ∪ T) = g j T)
    (hC : ∀ S ∈ Λ.powerset, C S = ∑ j ∈ coerc_side Λ p, spin S j * g j S) :
    gibbs Λ K 0 C = gibbs Λ K 0
        (fun S ↦ ∑ j ∈ coerc_side Λ p, g j S * Real.tanh (coerc_field Λ p K j S)) ∧
      gibbs Λ K 0
          (fun S ↦ ∑ j ∈ coerc_side Λ p, g j S ^ 2 / Real.cosh (coerc_field Λ p K j S) ^ 2) ≤
        gibbs Λ K 0 (fun S ↦ C S ^ 2) - gibbs Λ K 0 C ^ 2 := by
  have hU := coerc_side_union Λ p
  have hmem : ∀ X ∈ (coerc_side Λ p).powerset, ∀ T ∈ (coerc_side Λ (!p)).powerset,
      X ∪ T ∈ Λ.powerset := by
    intro X hX T hT
    rw [Finset.mem_powerset] at hX hT ⊢
    rw [← hU]
    exact Finset.union_subset_union hX hT
  have key := coerc_condVar (coerc_side_disjoint Λ p) (coerc_wEnergy Λ K) C (fun _ ↦ 0)
    (fun j T ↦ coerc_field Λ p K j T) g
    (fun X hX T hT ↦ by
      rw [zero_add, coerc_wEnergy_eq_sum_side Λ p K]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [coerc_spin_union_left (Finset.mem_powerset.1 hT) (Finset.mem_filter.1 hj).2,
        coerc_field_union Λ p K j (Finset.mem_powerset.1 hX)])
    (fun X hX T hT ↦ by
      rw [hC _ (hmem X hX T hT)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [coerc_spin_union_left (Finset.mem_powerset.1 hT) (Finset.mem_filter.1 hj).2,
        hg X hX T hT j hj])
    (fun S ↦ ∑ j ∈ coerc_side Λ p, g j S * Real.tanh (coerc_field Λ p K j S))
    (fun S ↦ ∑ j ∈ coerc_side Λ p, g j S ^ 2 / Real.cosh (coerc_field Λ p K j S) ^ 2)
    (fun X hX T hT ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [hg X hX T hT j hj, coerc_field_union Λ p K j (Finset.mem_powerset.1 hX)])
    (fun X hX T hT ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [hg X hX T hT j hj, coerc_field_union Λ p K j (Finset.mem_powerset.1 hX)])
  rw [hU] at key
  simp only [coerc_gibbs_eq]
  exact key

/-! ### Bounds on the fields -/

/-- At most two bonds of each direction meet a site: a sum of nonnegative direction weights
over the bonds at a site is at most twice the sum of the weights. -/
theorem coerc_sum_star_le (Λ : Finset Site) (p : Bool) (i : Site) {ρ : Fin 3 → ℝ}
    (hρ : ∀ d, 0 ≤ ρ d) : ∑ b ∈ coerc_star Λ p i, ρ b.2 ≤ 2 * ∑ d, ρ d := by
  have hinj : Set.InjOn (fun b : Bond ↦ (b.2, decide (b.1 = i))) (coerc_star Λ p i) := by
    rintro ⟨x, d⟩ hb ⟨x', d'⟩ hb' h
    have hb1 : coerc_end p (x, d) = i := (Finset.mem_filter.1 hb).2
    have hb2 : coerc_end p (x', d') = i := (Finset.mem_filter.1 hb').2
    simp only [Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨rfl, hx⟩ := h
    by_cases hxi : x = i
    · rw [hxi, hx.1 hxi]
    · have hx'i : x' ≠ i := fun h' ↦ hxi (hx.2 h')
      rcases coerc_end_pair p (x, d) with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd (h1.symm.trans hb1) hxi
      rcases coerc_end_pair p (x', d) with ⟨h2, -⟩ | ⟨h2, -⟩
      · exact absurd (h2.symm.trans hb2) hx'i
      have : x + unitVec d = x' + unitVec d := (h1.symm.trans hb1).trans (h2.symm.trans hb2).symm
      rw [add_right_cancel this]
  calc ∑ b ∈ coerc_star Λ p i, ρ b.2
      = ∑ q ∈ (coerc_star Λ p i).image (fun b : Bond ↦ (b.2, decide (b.1 = i))), ρ q.1 :=
        (Finset.sum_image (f := fun q : Fin 3 × Bool ↦ ρ q.1) hinj).symm
    _ ≤ ∑ q : Fin 3 × Bool, ρ q.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ ↦ hρ q.1
    _ = 2 * ∑ d, ρ d := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by simp [two_mul]

/-- For nonnegative weights, a field is at most `2 Σ_d u_d` in absolute value. -/
theorem coerc_abs_field_le (Λ : Finset Site) (p : Bool) {u : Fin 3 → ℝ} (hu : ∀ d, 0 ≤ u d)
    (i : Site) (S : Finset Site) : |coerc_field Λ p u i S| ≤ 2 * ∑ d, u d := by
  unfold coerc_field
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ ↦ ?_)) (coerc_sum_star_le Λ p i hu)
  rw [abs_mul, abs_spin, mul_one, abs_of_nonneg (hu _)]

/-- For nonnegative couplings, `sech²(field) ≥ sech²(2 Σ_d K_d)`. -/
theorem coerc_inv_cosh_sq_le (Λ : Finset Site) (p : Bool) {K : Fin 3 → ℝ} (hK : ∀ d, 0 ≤ K d)
    (i : Site) (S : Finset Site) :
    1 / Real.cosh (2 * ∑ d, K d) ^ 2 ≤ 1 / Real.cosh (coerc_field Λ p K i S) ^ 2 := by
  have hs : 0 ≤ 2 * ∑ d, K d := mul_nonneg zero_le_two (Finset.sum_nonneg fun d _ ↦ hK d)
  have h := Real.cosh_le_cosh.2 ((coerc_abs_field_le Λ p hK i S).trans (le_abs_self _))
  exact one_div_le_one_div_of_le (pow_pos (Real.cosh_pos _) 2)
    (pow_le_pow_left₀ (Real.cosh_pos _).le h 2)

/-- A sum of squared direction weights over the bonds, split by direction. -/
theorem coerc_sum_bonds_dir (Λ : Finset Site) (v : Fin 3 → ℝ) :
    ∑ b ∈ bonds Λ, v b.2 ^ 2 =
      ∑ d, v d ^ 2 * (((bonds Λ).filter (fun b ↦ b.2 = d)).card : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun b : Bond ↦ b.2) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.1 hb).2],
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### The first Griffiths inequality for anisotropic couplings -/

open Classical in
/-- The coupling of a lattice edge: `K_d` for an edge of direction `d`. -/
def coerc_edgeCoupling (K : Fin 3 → ℝ) (e : Sym2 Site) : ℝ :=
  if h : ∃ b : Bond, s(b.1, b.1 + unitVec b.2) = e then K (Classical.choose h).2 else 0

/-- The coupling of the edge of a bond of direction `d` is `K_d`. -/
theorem coerc_edgeCoupling_bond (K : Fin 3 → ℝ) (b : Bond) :
    coerc_edgeCoupling K s(b.1, b.1 + unitVec b.2) = K b.2 := by
  have h : ∃ b' : Bond, s(b'.1, b'.1 + unitVec b'.2) = s(b.1, b.1 + unitVec b.2) := ⟨b, rfl⟩
  simp only [coerc_edgeCoupling, h, ↓reduceDIte]
  rw [bond_sym2_injective (Classical.choose_spec h)]

/-- The zero-field anisotropic Gibbs state on `Λ` is the graph Gibbs state on its lattice
edges, with the direction-dependent couplings. -/
theorem coerc_gibbs_eq_graphGibbs (Λ : Finset Site) (K : Fin 3 → ℝ) (A : Finset Site → ℝ) :
    gibbs Λ K 0 A = graphGibbs Λ (latticeEdges Λ) (coerc_edgeCoupling K) A := by
  have hB : ∀ S, boltzmann Λ K 0 S =
      Real.exp (∑ e ∈ latticeEdges Λ, coerc_edgeCoupling K e * pairSpin S e) := by
    intro S
    rw [boltzmann, latticeEdges, Finset.sum_image fun b _ c _ h ↦ bond_sym2_injective h]
    simp [pairSpin, coerc_edgeCoupling_bond, mul_assoc]
  simp only [gibbs, graphGibbs, partitionFn, hB]

/-- The first Griffiths inequality for nonnegative anisotropic couplings. -/
theorem coerc_gibbs_prod_spin_nonneg (Λ : Finset Site) {K : Fin 3 → ℝ} (hK : ∀ d, 0 ≤ K d)
    {A : Finset Site} (hA : A ⊆ Λ) : 0 ≤ gibbs Λ K 0 (fun S ↦ ∏ x ∈ A, spin S x) := by
  rw [coerc_gibbs_eq_graphGibbs]
  refine graphGibbs_prod_spin_nonneg _ _ _ (latticeEdges_valid Λ) (fun e he ↦ ?_) A hA
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 he
  rw [coerc_edgeCoupling_bond]
  exact hK _

/-- Two-point functions are nonnegative for nonnegative anisotropic couplings. -/
theorem coerc_gibbs_spin_mul_spin_nonneg (Λ : Finset Site) {K : Fin 3 → ℝ}
    (hK : ∀ d, 0 ≤ K d) {y y' : Site} (hy : y ∈ Λ) (hy' : y' ∈ Λ) :
    0 ≤ gibbs Λ K 0 (fun S ↦ spin S y * spin S y') := by
  have e : (fun S : Finset Site ↦ spin S y * spin S y') =
      fun S ↦ ∏ x ∈ symmDiff ({y} : Finset Site) {y'}, spin S x := by
    funext S
    rw [← prod_spin_mul_prod_spin, Finset.prod_singleton, Finset.prod_singleton]
  rw [e]
  refine coerc_gibbs_prod_spin_nonneg Λ hK fun x hx ↦ ?_
  rcases Finset.mem_symmDiff.1 hx with ⟨h, _⟩ | ⟨h, _⟩
  · rwa [Finset.mem_singleton.1 h]
  · rwa [Finset.mem_singleton.1 h]

/-! ### Second moments of the fields -/

/-- The other end of a bond of the star of `i` lies in the region. -/
theorem coerc_end_not_mem {Λ : Finset Site} {p : Bool} {i : Site} {b : Bond}
    (hb : b ∈ coerc_star Λ p i) : coerc_end (!p) b ∈ Λ :=
  coerc_side_subset Λ (!p) (coerc_end_mem (Finset.mem_filter.1 hb).1 (!p))

/-- **Second moment of a field, same-sign weights.** For nonnegative couplings and nonnegative
weights `v`, `⟨field_i(v)²⟩ ≥ Σ_{b ∋ i} v_{d(b)}²` (the off-diagonal correlations are
nonnegative). -/
theorem coerc_gibbs_field_sq_ge (Λ : Finset Site) (p : Bool) {K v : Fin 3 → ℝ}
    (hK : ∀ d, 0 ≤ K d) (hv : ∀ d, 0 ≤ v d) (i : Site) :
    ∑ b ∈ coerc_star Λ p i, v b.2 ^ 2 ≤ gibbs Λ K 0 (fun S ↦ coerc_field Λ p v i S ^ 2) := by
  have hexp : (fun S : Finset Site ↦ coerc_field Λ p v i S ^ 2) = fun S ↦
      ∑ b ∈ coerc_star Λ p i, ∑ b' ∈ coerc_star Λ p i,
        v b.2 * v b'.2 * (spin S (coerc_end (!p) b) * spin S (coerc_end (!p) b')) := by
    funext S
    unfold coerc_field
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ by ring
  rw [hexp, gibbs_finset_sum]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  rw [gibbs_finset_sum]
  have hnn : ∀ b' ∈ coerc_star Λ p i, 0 ≤ gibbs Λ K 0 (fun S ↦
      v b.2 * v b'.2 * (spin S (coerc_end (!p) b) * spin S (coerc_end (!p) b'))) := by
    intro b' hb'
    rw [coerc_gibbs_const_mul]
    exact mul_nonneg (mul_nonneg (hv _) (hv _))
      (coerc_gibbs_spin_mul_spin_nonneg Λ hK (coerc_end_not_mem hb) (coerc_end_not_mem hb'))
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hb)
  have hone : (fun S : Finset Site ↦ spin S (coerc_end (!p) b) * spin S (coerc_end (!p) b)) =
      fun _ ↦ 1 := by
    funext S
    rcases spin_eq_one_or_neg_one S (coerc_end (!p) b) with h | h <;> rw [h] <;> norm_num
  rw [coerc_gibbs_const_mul, hone, coerc_gibbs_const]
  ring

/-- **Second moment of a linear statistic of one sublattice.** For nonnegative couplings and
any weights `w`, `⟨(Σ_{j of parity p} w_j σ_j)²⟩ ≥ sech²(2 Σ_d K_d) Σ_j w_j²` (conditioning on
the other sublattice). -/
theorem coerc_gibbs_linear_sq_ge (Λ : Finset Site) (p : Bool) {K : Fin 3 → ℝ}
    (hK : ∀ d, 0 ≤ K d) (w : Site → ℝ) :
    (∑ j ∈ coerc_side Λ p, w j ^ 2) / Real.cosh (2 * ∑ d, K d) ^ 2 ≤
      gibbs Λ K 0 (fun S ↦ (∑ j ∈ coerc_side Λ p, spin S j * w j) ^ 2) := by
  have h := (coerc_lattice_condVar Λ K p (fun S ↦ ∑ j ∈ coerc_side Λ p, spin S j * w j)
    (fun j _ ↦ w j) (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl)).2
  have h1 : (∑ j ∈ coerc_side Λ p, w j ^ 2) / Real.cosh (2 * ∑ d, K d) ^ 2 ≤
      gibbs Λ K 0 (fun S ↦
        ∑ j ∈ coerc_side Λ p, w j ^ 2 / Real.cosh (coerc_field Λ p K j S) ^ 2) := by
    have hc := coerc_gibbs_mono Λ K 0
      (A := fun _ ↦ (∑ j ∈ coerc_side Λ p, w j ^ 2) / Real.cosh (2 * ∑ d, K d) ^ 2)
      (B := fun S ↦ ∑ j ∈ coerc_side Λ p, w j ^ 2 / Real.cosh (coerc_field Λ p K j S) ^ 2)
      (fun S _ ↦ by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [div_eq_mul_one_div, div_eq_mul_one_div (w j ^ 2)]
        exact mul_le_mul_of_nonneg_left (coerc_inv_cosh_sq_le Λ p hK j S) (sq_nonneg _))
    rwa [coerc_gibbs_const] at hc
  nlinarith [sq_nonneg (gibbs Λ K 0 (fun S ↦ ∑ j ∈ coerc_side Λ p, spin S j * w j))]

/-- Two bonds with the same ends are equal. -/
theorem coerc_eq_of_end_eq {p : Bool} {b b' : Bond} (h1 : coerc_end p b = coerc_end p b')
    (h2 : coerc_end (!p) b = coerc_end (!p) b') : b = b' := by
  apply bond_sym2_injective
  show s(b.1, b.1 + unitVec b.2) = s(b'.1, b'.1 + unitVec b'.2)
  rw [← coerc_sym2_end p b, ← coerc_sym2_end p b', h1, h2]

/-- **Second moment of a field, signed weights.** For nonnegative couplings and any weights
`v`, `⟨field_i(v)²⟩ ≥ sech²(2 Σ_d K_d) Σ_{b ∋ i} v_{d(b)}²`: the neighbours of `i` lie in the
other sublattice, whose spins are conditionally independent given the sublattice of `i`. -/
theorem coerc_gibbs_field_sq_ge_signed (Λ : Finset Site) (p : Bool) {K : Fin 3 → ℝ}
    (hK : ∀ d, 0 ≤ K d) (v : Fin 3 → ℝ) (i : Site) :
    (∑ b ∈ coerc_star Λ p i, v b.2 ^ 2) / Real.cosh (2 * ∑ d, K d) ^ 2 ≤
      gibbs Λ K 0 (fun S ↦ coerc_field Λ p v i S ^ 2) := by
  set w : Site → ℝ := fun y ↦
    ∑ b ∈ (coerc_star Λ p i).filter (fun b ↦ coerc_end (!p) b = y), v b.2 with hw
  have hmaps : ∀ b ∈ coerc_star Λ p i, coerc_end (!p) b ∈ coerc_side Λ (!p) := fun b hb ↦
    coerc_end_mem (Finset.mem_filter.1 hb).1 (!p)
  have hfield : (fun S : Finset Site ↦ coerc_field Λ p v i S ^ 2) = fun S ↦
      (∑ y ∈ coerc_side Λ (!p), spin S y * w y) ^ 2 := by
    funext S
    congr 1
    unfold coerc_field
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [(Finset.mem_filter.1 hb).2]
    ring
  have hsq : ∀ y ∈ coerc_side Λ (!p), w y ^ 2 =
      ∑ b ∈ (coerc_star Λ p i).filter (fun b ↦ coerc_end (!p) b = y), v b.2 ^ 2 := by
    intro y _
    rcases ((coerc_star Λ p i).filter (fun b ↦ coerc_end (!p) b = y)).eq_empty_or_nonempty
      with h0 | ⟨a, ha⟩
    · simp [hw, h0]
    · have hsing : (coerc_star Λ p i).filter (fun b ↦ coerc_end (!p) b = y) = {a} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb ↦ ?_⟩
        obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
        obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
        exact coerc_eq_of_end_eq
          ((Finset.mem_filter.1 hb1).2.trans (Finset.mem_filter.1 ha1).2.symm)
          (hb2.trans ha2.symm)
      simp [hw, hsing]
  have hsum : ∑ y ∈ coerc_side Λ (!p), w y ^ 2 = ∑ b ∈ coerc_star Λ p i, v b.2 ^ 2 := by
    rw [Finset.sum_congr rfl hsq]
    exact Finset.sum_fiberwise_of_maps_to hmaps _
  rw [hfield, ← hsum]
  exact coerc_gibbs_linear_sq_ge Λ (!p) hK w

end

end Ising3D

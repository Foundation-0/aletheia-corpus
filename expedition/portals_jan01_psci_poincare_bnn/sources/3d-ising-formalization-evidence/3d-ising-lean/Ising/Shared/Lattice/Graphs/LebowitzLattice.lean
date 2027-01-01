import Ising.Shared.Lattice.Graphs.LebowitzProduct
import Ising.Shared.Lattice.Graphs.LatticeGibbsBridge
import Ising.Shared.Criticality.Susceptibility.Limit

/-!
# Lebowitz's inequality in product form on the cubes of `ℤ³`

For the isotropic zero-field Ising model on the cube `cube n` with free boundary, at `β ≥ 0`,
for a site `u` of the cube and a bond `b = {x, y}` of the cube,

`⟨σ_0 σ_u σ_x σ_y⟩ - ⟨σ_0 σ_u⟩ ⟨σ_x σ_y⟩ ≤ ⟨σ_0 σ_x⟩ ⟨σ_u σ_y⟩ + ⟨σ_0 σ_y⟩ ⟨σ_u σ_x⟩`

(`lebowitzProd_cov_pair_bondSpin_le`). The sites `0, u, x, y` are not assumed distinct; only
`x ≠ y` holds, for the two ends of a bond. The proof splits accordingly.

* If `u = 0`, the left-hand side vanishes and the right-hand side is nonnegative by Griffiths'
  first inequality.
* If `{x, y} = {0, u}`, the four-spin observable is `1` and one of the products on the right is
  `1`.
* If exactly one of `x, y` is one of `0, u`, the four-spin observable is a pair `σ_p σ_q`, one
  of the products on the right is `1 · ⟨σ_p σ_q⟩`, and the subtracted product is nonnegative.
* If the four sites are distinct, this is the inequality on a finite graph,
  `graphGibbs_prod_spin_mul_pair_sub_le_prod`, with `C = {0, u}`.

Summed over `u` and `b`, the left-hand side is the `β`-derivative of the finite-volume
susceptibility (`SuscMeanFieldDeriv.lean`).
-/

namespace Ising3D

/-- A spin squares to one: `σ_x σ_x = 1`. -/
theorem lebowitzProd_spin_mul_self {α : Type*} [DecidableEq α] (S : Finset α) (x : α) :
    spin S x * spin S x = 1 := by
  unfold spin
  split_ifs <;> norm_num

/-- The finite-volume Gibbs expectation of the constant observable `1` is `1`. -/
theorem lebowitzProd_gibbs_const_one (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) :
    gibbs Λ K h (fun _ ↦ 1) = 1 := by
  simp only [gibbs, one_mul]
  exact div_self (partitionFn_pos Λ K h).ne'

/-- The origin belongs to every centred cube. -/
theorem lebowitzProd_zero_mem_cube (n : ℕ) : (0 : Site) ∈ cube n :=
  mem_cube_iff_abs_le.2 fun d ↦ by simp

/-- In a cube, `⟨σ_p σ_p⟩ = 1`. -/
theorem lebowitzProd_gibbs_pair_self (n : ℕ) (β : ℝ) (p : Site) :
    gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S p * spin S p) = 1 := by
  simp only [lebowitzProd_spin_mul_self, lebowitzProd_gibbs_const_one]

/-- In a cube, `⟨σ_p σ_q⟩ = ⟨σ_q σ_p⟩`. -/
theorem lebowitzProd_gibbs_pair_comm (n : ℕ) (β : ℝ) (p q : Site) :
    gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S p * spin S q) =
      gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S q * spin S p) := by
  simp only [mul_comm]

/-- **Lebowitz's inequality, product form, on a cube.** For `β ≥ 0`, a site `u` of the cube
`cube n` and a bond `b = {x, y}` of the cube, with `x = b.1` and `y = b.1 + e_{b.2}`,
`⟨σ_0 σ_u σ_x σ_y⟩ - ⟨σ_0 σ_u⟩ ⟨σ_x σ_y⟩ ≤ ⟨σ_0 σ_x⟩ ⟨σ_u σ_y⟩ + ⟨σ_0 σ_y⟩ ⟨σ_u σ_x⟩`,
all expectations being taken in the cube with free boundary. The sites `0, u, x, y` need not be
distinct. -/
theorem lebowitzProd_cov_pair_bondSpin_le {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) {u : Site}
    (hu : u ∈ cube n) (b : Bond) (hb : b ∈ bonds (cube n)) :
    gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S u * bondSpin b S) -
        gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S u) *
          gibbs (cube n) (fun _ ↦ β) 0 (bondSpin b) ≤
      gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S b.1) *
          gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S u * spin S (b.1 + unitVec b.2)) +
        gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S (b.1 + unitVec b.2)) *
          gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S u * spin S b.1) := by
  obtain ⟨hx, hy⟩ := mem_bonds_iff.1 hb
  have h0 := lebowitzProd_zero_mem_cube n
  set x := b.1 with hxdef
  set y := b.1 + unitVec b.2 with hydef
  have hxy : x ≠ y := bond_fst_ne_snd b
  set g : (Finset Site → ℝ) → ℝ := fun A ↦ gibbs (cube n) (fun _ ↦ β) 0 A with hg
  have hbs : bondSpin b = fun S ↦ spin S x * spin S y := rfl
  have nn : ∀ p q, p ∈ cube n → q ∈ cube n → 0 ≤ g (fun S ↦ spin S p * spin S q) :=
    fun p q hp hq ↦ suscGibbs_pair_nonneg hβ hp hq
  have one : ∀ p, g (fun S ↦ spin S p * spin S p) = 1 := lebowitzProd_gibbs_pair_self n β
  have obs : ∀ S, spin S 0 * spin S u * bondSpin b S =
      (spin S 0 * spin S u) * (spin S x * spin S y) := fun S ↦ rfl
  -- the subtracted product is nonnegative
  have hsub : 0 ≤ g (fun S ↦ spin S 0 * spin S u) * g (bondSpin b) := by
    rw [hbs]; exact mul_nonneg (nn _ _ h0 hu) (nn _ _ hx hy)
  have hR1 := mul_nonneg (nn _ _ h0 hx) (nn _ _ hu hy)
  have hR2 := mul_nonneg (nn _ _ h0 hy) (nn _ _ hu hx)
  by_cases hu0 : u = 0
  · -- `σ_0 σ_0 = 1`: the covariance vanishes
    subst hu0
    have e : (fun S ↦ spin S 0 * spin S 0 * bondSpin b S) = bondSpin b := by
      funext S; rw [lebowitzProd_spin_mul_self, one_mul]
    have e1 := one 0
    simp only [hg] at e1
    rw [e, e1, one_mul, sub_self]
    exact add_nonneg hR1 hR2
  -- in all remaining cases the observable is a pair, or `1`
  by_cases hx0 : x = 0
  · by_cases hyu : y = u
    · -- `{x, y} = {0, u}`
      have e : (fun S ↦ spin S 0 * spin S u * bondSpin b S) = fun _ ↦ 1 := by
        funext S; rw [obs, ← hx0, ← hyu]; unfold spin; split_ifs <;> norm_num
      have e1 : g (fun S ↦ spin S 0 * spin S x) = 1 := by rw [hx0]; exact one 0
      have e2 : g (fun S ↦ spin S u * spin S y) = 1 := by rw [hyu]; exact one u
      simp only [hg] at e1 e2 hsub hR2 ⊢
      rw [e, lebowitzProd_gibbs_const_one, e1, e2]
      linarith
    · -- `x = 0`: the observable is `σ_u σ_y`
      have e : (fun S ↦ spin S 0 * spin S u * bondSpin b S) = fun S ↦ spin S u * spin S y := by
        funext S; rw [obs, ← hx0]
        have := lebowitzProd_spin_mul_self S x
        calc spin S x * spin S u * (spin S x * spin S y)
            = (spin S x * spin S x) * (spin S u * spin S y) := by ring
          _ = spin S u * spin S y := by rw [this, one_mul]
      have e1 : g (fun S ↦ spin S 0 * spin S x) = 1 := by rw [hx0]; exact one 0
      simp only [hg] at e1 hsub hR2 ⊢
      rw [e, e1, one_mul]
      linarith
  by_cases hy0 : y = 0
  · by_cases hxu : x = u
    · have e : (fun S ↦ spin S 0 * spin S u * bondSpin b S) = fun _ ↦ 1 := by
        funext S; rw [obs, ← hy0, ← hxu]; unfold spin; split_ifs <;> norm_num
      have e1 : g (fun S ↦ spin S 0 * spin S y) = 1 := by rw [hy0]; exact one 0
      have e2 : g (fun S ↦ spin S u * spin S x) = 1 := by rw [hxu]; exact one u
      simp only [hg] at e1 e2 hsub hR1 ⊢
      rw [e, lebowitzProd_gibbs_const_one, e1, e2]
      linarith
    · have e : (fun S ↦ spin S 0 * spin S u * bondSpin b S) = fun S ↦ spin S u * spin S x := by
        funext S; rw [obs, ← hy0]
        have := lebowitzProd_spin_mul_self S y
        calc spin S y * spin S u * (spin S x * spin S y)
            = (spin S y * spin S y) * (spin S u * spin S x) := by ring
          _ = spin S u * spin S x := by rw [this, one_mul]
      have e1 : g (fun S ↦ spin S 0 * spin S y) = 1 := by rw [hy0]; exact one 0
      simp only [hg] at e1 hsub hR1 ⊢
      rw [e, e1, one_mul]
      linarith
  by_cases hxu : x = u
  · -- the observable is `σ_0 σ_y`
    have e : (fun S ↦ spin S 0 * spin S u * bondSpin b S) = fun S ↦ spin S 0 * spin S y := by
      funext S; rw [obs, ← hxu]
      have := lebowitzProd_spin_mul_self S x
      calc spin S 0 * spin S x * (spin S x * spin S y)
          = spin S 0 * (spin S x * spin S x) * spin S y := by ring
        _ = spin S 0 * spin S y := by rw [this, mul_one]
    have e2 : g (fun S ↦ spin S u * spin S x) = 1 := by rw [hxu]; exact one u
    simp only [hg] at e2 hsub hR1 ⊢
    rw [e, e2, mul_one]
    linarith
  by_cases hyu : y = u
  · have e : (fun S ↦ spin S 0 * spin S u * bondSpin b S) = fun S ↦ spin S 0 * spin S x := by
      funext S; rw [obs, ← hyu]
      have := lebowitzProd_spin_mul_self S y
      calc spin S 0 * spin S y * (spin S x * spin S y)
          = spin S 0 * spin S x * (spin S y * spin S y) := by ring
        _ = spin S 0 * spin S x := by rw [this, mul_one]
    have e2 : g (fun S ↦ spin S u * spin S y) = 1 := by rw [hyu]; exact one u
    simp only [hg] at e2 hsub hR2 ⊢
    rw [e, e2, mul_one]
    linarith
  -- generic case: four distinct sites, the graph inequality with `C = {0, u}`
  have h0u : (0 : Site) ≠ u := fun h ↦ hu0 h.symm
  have hC : ({0, u} : Finset Site) ⊆ cube n := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact h0
    · rw [Finset.mem_singleton.1 hv]; exact hu
  have hxC : x ∉ ({0, u} : Finset Site) := by simp [hx0, hxu]
  have hyC : y ∉ ({0, u} : Finset Site) := by simp [hy0, hyu]
  have key := graphGibbs_prod_spin_mul_pair_sub_le_prod (cube n) (latticeEdges (cube n))
    (fun _ ↦ β) (latticeEdges_valid _) (fun _ _ ↦ hβ) {0, u} hC x y hx hy hxy hxC hyC
  have eC : ∀ S, (∏ v ∈ ({0, u} : Finset Site), spin S v) = spin S 0 * spin S u := fun S ↦
    Finset.prod_pair h0u
  have e0 : (insert y ({0, u} : Finset Site)).erase 0 = {y, u} := by
    ext v; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hv0, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd rfl hv0
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hy0, Or.inl rfl⟩
      · exact ⟨hu0, Or.inr (Or.inr rfl)⟩
  have eu : (insert y ({0, u} : Finset Site)).erase u = {y, 0} := by
    ext v; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hvu, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hvu
    · rintro (rfl | rfl)
      · exact ⟨hyu, Or.inl rfl⟩
      · exact ⟨h0u, Or.inr (Or.inl rfl)⟩
  rw [Finset.sum_pair h0u, e0, eu] at key
  have hyu' : y ∉ ({u} : Finset Site) := by simpa using hyu
  have hy0' : y ∉ ({0} : Finset Site) := by simpa using hy0
  simp only [eC, Finset.prod_insert hyu', Finset.prod_insert hy0', Finset.prod_singleton,
    ← gibbs_eq_graphGibbs] at key
  have e1 : (fun S ↦ spin S 0 * spin S u * bondSpin b S) =
      fun S ↦ spin S 0 * spin S u * (spin S x * spin S y) := rfl
  rw [e1, hbs]
  have c1 := lebowitzProd_gibbs_pair_comm n β y u
  have c2 := lebowitzProd_gibbs_pair_comm n β y 0
  rw [c1, c2] at key
  linarith

end Ising3D

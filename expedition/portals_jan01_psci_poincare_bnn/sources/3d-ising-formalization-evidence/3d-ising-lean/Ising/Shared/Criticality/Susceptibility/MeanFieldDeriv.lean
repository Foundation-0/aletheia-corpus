import Ising.Shared.Lattice.Graphs.LebowitzLattice
import Ising.Shared.Lattice.GibbsStates.LatticeCovBound

/-!
# The finite-volume susceptibility grows at most like `6 χ²`

Let `suscCube n β = Σ_{u ∈ cube n} ⟨σ_0 σ_u⟩_{cube n}` be the susceptibility at the origin of
the cube `cube n` with free boundary. Its `β`-derivative is a sum of truncated correlations,

`d/dβ suscCube n β = Σ_{u ∈ cube n} Σ_{b ∈ bonds (cube n)} (⟨σ_0 σ_u σ_b⟩ - ⟨σ_0 σ_u⟩ ⟨σ_b⟩)`

(`susc_meanField_hasDerivAt_suscCube`), where `σ_b = σ_x σ_y` for the bond `b = (x, d)` with
ends `x` and `y = x + e_d`. Let `0 ≤ β ≤ β₂` with the two-point function `G` at `β₂` summable,
and `χ₂ = χ(β₂) = Σ_z G(z)`.

* By Lebowitz's inequality in product form (`lebowitzProd_cov_pair_bondSpin_le`), each term is
  at most `⟨σ_0 σ_x⟩ ⟨σ_u σ_y⟩ + ⟨σ_0 σ_y⟩ ⟨σ_u σ_x⟩`.
* By Griffiths' inequalities, a two-point function of the cube at `β` is at most the
  infinite-volume one at `β₂`: `⟨σ_p σ_q⟩ ≤ G(q - p)`.
* Summing over `u` first, `Σ_u G(y - u) ≤ χ₂` and `Σ_u G(x - u) ≤ χ₂`
  (`susc_meanField_sum_twoPoint_sub_le`).
* Summing over the bonds next, `Σ_b G(x) ≤ 3 χ₂` and `Σ_b G(y) ≤ 3 χ₂`: a site is the first
  end `x` of at most three bonds and the second end `x + e_d` of at most three bonds
  (`sum_bonds_sub_le_three_mul_tsum_cov`, `susc_meanField_sum_bonds_add_le`).

Hence the derivative is at most `6 χ₂²` (`susc_meanField_deriv_suscCube_le`), and by the mean
value inequality `suscCube n β₂ - suscCube n β₁ ≤ 6 χ(β₂)² (β₂ - β₁)` for `0 ≤ β₁ ≤ β₂`,
uniformly in `n` (`susc_meanField_suscCube_sub_le`).
-/

namespace Ising3D

/-- For a nonnegative summable function `f` on the lattice and a finite set `s` of bonds,
`Σ_{(x, d) ∈ s} f (x + e_d) ≤ 3 Σ_x f x`: a site is the second end `x + e_d` of at most three
bonds `(x, d)`. -/
theorem susc_meanField_sum_bonds_add_le (s : Finset Bond) (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : Summable f) : ∑ b ∈ s, f (b.1 + unitVec b.2) ≤ 3 * ∑' x, f x := by
  have hsub : s ⊆ s.image Prod.fst ×ˢ (Finset.univ : Finset (Fin 3)) := fun b hb ↦
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hb, Finset.mem_univ _⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ hf _).trans ?_
  rw [Finset.sum_product_right]
  have h1 : ∀ d : Fin 3, ∑ x ∈ s.image Prod.fst, f (x + unitVec d) ≤ ∑' x, f x := by
    intro d
    rw [← Finset.sum_image (f := f) (g := fun x ↦ x + unitVec d)
      fun x _ y _ h ↦ add_right_cancel h]
    exact hs.sum_le_tsum _ fun x _ ↦ hf x
  calc ∑ d : Fin 3, ∑ x ∈ s.image Prod.fst, f (x + unitVec d) ≤ ∑ _d : Fin 3, ∑' x, f x :=
        Finset.sum_le_sum fun d _ ↦ h1 d
    _ = 3 * ∑' x, f x := by simp

/-- When the two-point function at `β₂ ≥ 0` is summable, `Σ_{u ∈ cube n} G(p - u) ≤ χ(β₂)` for
every site `p`, where `G` is the two-point function at `β₂`. -/
theorem susc_meanField_sum_twoPoint_sub_le {n : ℕ} {β₂ : ℝ} (hβ₂ : 0 ≤ β₂)
    (hχ : Summable (twoPoint β₂)) (p : Site) :
    ∑ u ∈ cube n, twoPoint β₂ (p - u) ≤ susceptibility β₂ := by
  rw [← Finset.sum_image (f := twoPoint β₂) (g := fun u ↦ p - u)
    fun x _ y _ h ↦ sub_right_injective h]
  exact hχ.sum_le_tsum _ fun x _ ↦ twoPoint_nonneg β₂ hβ₂ x

/-- The sum of truncated correlations `Σ_u Σ_b (⟨σ_0 σ_u σ_b⟩ - ⟨σ_0 σ_u⟩ ⟨σ_b⟩)` over the sites
`u` and the bonds `b` of a cube, at `0 ≤ β ≤ β₂`, is at most `6 χ(β₂)²` when the two-point
function at `β₂` is summable. By `susc_meanField_hasDerivAt_suscCube` this sum is the
`β`-derivative of the cube susceptibility. -/
theorem susc_meanField_deriv_suscCube_le (n : ℕ) {β β₂ : ℝ} (hβ : 0 ≤ β) (hββ₂ : β ≤ β₂)
    (hχ : Summable (twoPoint β₂)) :
    ∑ u ∈ cube n, ∑ b ∈ bonds (cube n),
      (gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S u * bondSpin b S) -
        gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S u) *
          gibbs (cube n) (fun _ ↦ β) 0 (bondSpin b)) ≤ 6 * susceptibility β₂ ^ 2 := by
  have hβ₂ : 0 ≤ β₂ := hβ.trans hββ₂
  set χ₂ := susceptibility β₂ with hχ₂
  have hχ0 : 0 ≤ χ₂ := tsum_nonneg (twoPoint_nonneg β₂ hβ₂)
  set T : Site → Site → ℝ := fun p q ↦ twoPoint β₂ (q - p) with hT
  have hTle : ∀ p q, p ∈ cube n → q ∈ cube n →
      gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S p * spin S q) ≤ T p q := fun p q hp hq ↦
    (suscGibbs_pair_le_twoPoint hβ hp hq).trans (twoPoint_mono_beta hβ hββ₂ _)
  have hTnn : ∀ p q, 0 ≤ T p q := fun p q ↦ twoPoint_nonneg β₂ hβ₂ _
  have h0 := lebowitzProd_zero_mem_cube n
  -- termwise bound
  have hterm : ∀ u ∈ cube n, ∀ b ∈ bonds (cube n),
      gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S u * bondSpin b S) -
        gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S u) *
          gibbs (cube n) (fun _ ↦ β) 0 (bondSpin b) ≤
      T 0 b.1 * T u (b.1 + unitVec b.2) + T 0 (b.1 + unitVec b.2) * T u b.1 := by
    intro u hu b hb
    obtain ⟨hx, hy⟩ := mem_bonds_iff.1 hb
    refine (lebowitzProd_cov_pair_bondSpin_le hβ hu b hb).trans (add_le_add ?_ ?_)
    · exact mul_le_mul (hTle _ _ h0 hx) (hTle _ _ hu hy) (suscGibbs_pair_nonneg hβ hu hy)
        (hTnn _ _)
    · exact mul_le_mul (hTle _ _ h0 hy) (hTle _ _ hu hx) (suscGibbs_pair_nonneg hβ hu hx)
        (hTnn _ _)
  refine (Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun b hb ↦ hterm u hu b hb).trans ?_
  rw [Finset.sum_comm]
  have hinner : ∀ b ∈ bonds (cube n),
      ∑ u ∈ cube n, (T 0 b.1 * T u (b.1 + unitVec b.2) + T 0 (b.1 + unitVec b.2) * T u b.1) ≤
        (T 0 b.1 + T 0 (b.1 + unitVec b.2)) * χ₂ := by
    intro b _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (susc_meanField_sum_twoPoint_sub_le hβ₂ hχ _) (hTnn _ _))
      (mul_le_mul_of_nonneg_left (susc_meanField_sum_twoPoint_sub_le hβ₂ hχ _) (hTnn _ _))
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib]
  have hA : ∑ b ∈ bonds (cube n), T 0 b.1 ≤ 3 * χ₂ := by
    have := sum_bonds_sub_le_three_mul_tsum_cov (bonds (cube n)) (twoPoint β₂)
      (twoPoint_nonneg β₂ hβ₂) hχ 0
    rw [hχ₂]
    simpa [hT, susceptibility] using this
  have hB : ∑ b ∈ bonds (cube n), T 0 (b.1 + unitVec b.2) ≤ 3 * χ₂ := by
    have := susc_meanField_sum_bonds_add_le (bonds (cube n)) (twoPoint β₂)
      (twoPoint_nonneg β₂ hβ₂) hχ
    rw [hχ₂]
    simpa [hT, susceptibility] using this
  nlinarith

/-- The cube susceptibility `suscCube n` is differentiable in `β`, with derivative the sum over
the sites `u` and the bonds `b` of the cube of the truncated correlations
`⟨σ_0 σ_u σ_b⟩ - ⟨σ_0 σ_u⟩ ⟨σ_b⟩`. -/
theorem susc_meanField_hasDerivAt_suscCube (n : ℕ) (β : ℝ) :
    HasDerivAt (fun β' ↦ suscCube n β')
      (∑ u ∈ cube n, ∑ b ∈ bonds (cube n),
        (gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S u * bondSpin b S) -
          gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S u) *
            gibbs (cube n) (fun _ ↦ β) 0 (bondSpin b))) β := by
  unfold suscCube
  exact HasDerivAt.fun_sum fun u _ ↦ hasDerivAt_gibbs (cube n) _ β

/-- **Finite-volume difference inequality.** For `0 ≤ β₁ ≤ β₂` with the two-point function at
`β₂` summable, `suscCube n β₂ - suscCube n β₁ ≤ 6 χ(β₂)² (β₂ - β₁)`, uniformly in `n`. -/
theorem susc_meanField_suscCube_sub_le (n : ℕ) {β₁ β₂ : ℝ} (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
    (hχ : Summable (twoPoint β₂)) :
    suscCube n β₂ - suscCube n β₁ ≤ 6 * susceptibility β₂ ^ 2 * (β₂ - β₁) := by
  refine (convex_Icc β₁ β₂).image_sub_le_mul_sub_of_deriv_le (f := fun β' ↦ suscCube n β')
    (fun x _ ↦ (susc_meanField_hasDerivAt_suscCube n x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (susc_meanField_hasDerivAt_suscCube n x).differentiableAt.differentiableWithinAt) ?_
    β₁ (Set.left_mem_Icc.2 h₁₂) β₂ (Set.right_mem_Icc.2 h₁₂) h₁₂
  rw [interior_Icc]
  intro x hx
  rw [(susc_meanField_hasDerivAt_suscCube n x).deriv]
  exact susc_meanField_deriv_suscCube_le n (h₁.trans hx.1.le) hx.2.le hχ

end Ising3D

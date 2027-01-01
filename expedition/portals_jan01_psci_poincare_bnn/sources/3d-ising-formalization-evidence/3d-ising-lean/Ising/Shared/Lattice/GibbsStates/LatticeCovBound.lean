import Ising.Shared.Lattice.Currents.SourceSwitchBound
import Ising.Shared.Lattice.GibbsStates.GibbsBetaMono

/-!
# Uniform bounds for the `β`-derivative of finite-volume correlations
-/

namespace Ising3D

/-- The covariance of a spin product with a bond not touching it is bounded by two-point
functions at any larger coupling. -/
theorem gibbs_prod_spin_mul_bondSpin_sub_le (n : ℕ) {β β₂ : ℝ} (hβ : 0 ≤ β) (hβ₂ : β ≤ β₂)
    (C : Finset Site) (hC : C ⊆ cube n) (b : Bond) (hb : b ∈ bonds (cube n))
    (hb₁ : b.1 ∉ C) (hb₂ : b.1 + unitVec b.2 ∉ C) :
    gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ (∏ x ∈ C, spin S x) * bondSpin b S) -
        gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ C, spin S x) *
          gibbs (cube n) (fun _ ↦ β) 0 (bondSpin b) ≤
      ∑ c ∈ C, twoPoint β₂ (b.1 - c) := by
  rw [mem_bonds_iff] at hb
  have hne : b.1 ≠ b.1 + unitVec b.2 := by
    intro h
    have h' := congrFun (left_eq_add.mp h) b.2
    simp [unitVec] at h'
  have key := graphGibbs_prod_spin_mul_pair_sub_le (cube n) (latticeEdges (cube n))
    (fun _ ↦ β) (latticeEdges_valid _) (fun _ _ ↦ hβ) C hC b.1 (b.1 + unitVec b.2) hb.1 hb.2
    hne hb₁ hb₂
  simp only [gibbs_eq_graphGibbs]
  refine key.trans (Finset.sum_le_sum fun c hc ↦ ?_)
  have hcx : c ≠ b.1 := fun h ↦ hb₁ (h ▸ hc)
  have hsub : ({c, b.1} : Finset Site) ⊆ cube n := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hC hc
    · rw [Finset.mem_singleton.1 hy]
      exact hb.1
  have hz : (0 : Site) ≠ b.1 - c := fun h ↦ hcx (sub_eq_zero.1 h.symm).symm
  rw [← gibbs_eq_graphGibbs, spin_pair_eq_prod hcx]
  refine (gibbs_cube_le_gibbsInf β hβ {c, b.1} n hsub).trans
    ((gibbsInf_prod_spin_mono_beta _ hβ hβ₂).trans (le_of_eq ?_))
  rw [twoPoint, spin_pair_eq_prod hz,
    ← gibbsInf_image_add β₂ (hβ.trans hβ₂) ({0, b.1 - c} : Finset Site) c]
  simp

/-- A bound for the `β`-derivative of the correlation `⟨σ_C⟩`, uniform in the volume and in
`β ≤ β₂`, when the susceptibility at `β₂` is finite. -/
noncomputable def covBound (C : Finset Site) (β₂ : ℝ) : ℝ :=
  6 * C.card + 3 * C.card * ∑' x : Site, twoPoint β₂ x

/-- A finite-volume expectation of an observable bounded above by `1` is at most `1`. -/
theorem cov_gibbs_le_one_of_le_one (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ)
    (A : Finset Site → ℝ) (hA : ∀ S, A S ≤ 1) : gibbs Λ K h A ≤ 1 := by
  rw [gibbs, div_le_one (partitionFn_pos Λ K h), partitionFn]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  have hw : 0 ≤ boltzmann Λ K h S := (Real.exp_pos _).le
  simpa using mul_le_mul_of_nonneg_right (hA S) hw

/-- The covariance of a spin product with a bond of the cube is at most `1`. -/
theorem cov_bondSpin_term_le_one (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) (C : Finset Site)
    (hC : C ⊆ cube n) (b : Bond) (hb : b ∈ bonds (cube n)) :
    gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ (∏ x ∈ C, spin S x) * bondSpin b S) -
        gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ C, spin S x) *
          gibbs (cube n) (fun _ ↦ β) 0 (bondSpin b) ≤ 1 := by
  rw [mem_bonds_iff] at hb
  have hne : b.1 ≠ b.1 + unitVec b.2 := by
    intro h
    have h' := congrFun (left_eq_add.mp h) b.2
    simp [unitVec] at h'
  have h1 : gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ (∏ x ∈ C, spin S x) * bondSpin b S) ≤ 1 :=
    cov_gibbs_le_one_of_le_one _ _ _ _ fun S ↦ (le_abs_self _).trans
      (le_of_eq (by simp [bondSpin, abs_mul, Finset.abs_prod, abs_spin]))
  have h2 : 0 ≤ gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ C, spin S x) := by
    rw [gibbs_eq_graphGibbs]
    exact graphGibbs_prod_spin_nonneg _ _ _ (latticeEdges_valid _) (fun _ _ ↦ hβ) C hC
  have h3 : 0 ≤ gibbs (cube n) (fun _ ↦ β) 0 (bondSpin b) := by
    have hsub : ({b.1, b.1 + unitVec b.2} : Finset Site) ⊆ cube n := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hb.1
      · rw [Finset.mem_singleton.1 hy]
        exact hb.2
    have e : bondSpin b =
        fun S ↦ ∏ y ∈ ({b.1, b.1 + unitVec b.2} : Finset Site), spin S y :=
      spin_pair_eq_prod hne
    rw [e, gibbs_eq_graphGibbs]
    exact graphGibbs_prod_spin_nonneg _ _ _ (latticeEdges_valid _) (fun _ _ ↦ hβ) _ hsub
  nlinarith [mul_nonneg h2 h3]

/-- At most `6 |C|` bonds of a region meet a finite set `C` of sites. -/
theorem card_bonds_filter_meet_le_cov (Λ C : Finset Site) :
    ((bonds Λ).filter fun b ↦ b.1 ∈ C ∨ b.1 + unitVec b.2 ∈ C).card ≤ 6 * C.card := by
  rw [Finset.filter_or]
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : ((bonds Λ).filter fun b ↦ b.1 ∈ C).card ≤ 3 * C.card := by
    have hsub : ((bonds Λ).filter fun b ↦ b.1 ∈ C) ⊆ C ×ˢ (Finset.univ : Finset (Fin 3)) :=
      fun b hb ↦ Finset.mem_product.2 ⟨(Finset.mem_filter.1 hb).2, Finset.mem_univ _⟩
    refine (Finset.card_le_card hsub).trans ?_
    simp [Finset.card_product, mul_comm]
  have h2 : ((bonds Λ).filter fun b ↦ b.1 + unitVec b.2 ∈ C).card ≤ 3 * C.card := by
    refine (Finset.card_le_card_of_injOn (t := C ×ˢ (Finset.univ : Finset (Fin 3)))
      (fun b : Bond ↦ (b.1 + unitVec b.2, b.2)) ?_ ?_).trans ?_
    · intro b hb
      exact Finset.mem_product.2 ⟨(Finset.mem_filter.1 hb).2, Finset.mem_univ _⟩
    · rintro ⟨x, d⟩ _ ⟨y, e⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h, rfl⟩ := h
      rw [add_left_inj] at h
      rw [h]
    · simp [Finset.card_product, mul_comm]
  omega

/-- Summing a nonnegative summable function of `b.1 - c` over a finite set of bonds gives at
most three times its total sum. -/
theorem sum_bonds_sub_le_three_mul_tsum_cov (s : Finset Bond) (f : Site → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hs : Summable f) (c : Site) :
    ∑ b ∈ s, f (b.1 - c) ≤ 3 * ∑' x, f x := by
  have hsub : s ⊆ s.image Prod.fst ×ˢ (Finset.univ : Finset (Fin 3)) := fun b hb ↦
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hb, Finset.mem_univ _⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ hf _).trans ?_
  rw [Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  have himg := Finset.sum_image (f := f) (s := s.image Prod.fst) (g := fun x ↦ x - c)
    fun x _ y _ h ↦ sub_left_injective h
  rw [← himg]
  gcongr
  exact hs.sum_le_tsum _ fun x _ ↦ hf x

/-- The `β`-derivative of a finite-volume correlation is at most `covBound`. -/
theorem sum_bonds_cov_le_covBound (n : ℕ) {β β₂ : ℝ} (hβ : 0 ≤ β) (hβ₂ : β ≤ β₂)
    (hχ : Summable (twoPoint β₂)) (C : Finset Site) (hC : C ⊆ cube n) :
    ∑ b ∈ bonds (cube n),
        (gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ (∏ x ∈ C, spin S x) * bondSpin b S) -
          gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ C, spin S x) *
            gibbs (cube n) (fun _ ↦ β) 0 (bondSpin b)) ≤
      covBound C β₂ := by
  rw [← Finset.sum_filter_add_sum_filter_not (bonds (cube n))
    (fun b : Bond ↦ b.1 ∈ C ∨ b.1 + unitVec b.2 ∈ C), covBound]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun b hb ↦
      cov_bondSpin_term_le_one n hβ C hC b (Finset.mem_filter.1 hb).1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_bonds_filter_meet_le_cov (cube n) C
  · calc _ ≤ ∑ b ∈ (bonds (cube n)).filter (fun b : Bond ↦ ¬(b.1 ∈ C ∨ b.1 + unitVec b.2 ∈ C)),
          ∑ c ∈ C, twoPoint β₂ (b.1 - c) := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          rw [Finset.mem_filter, not_or] at hb
          exact gibbs_prod_spin_mul_bondSpin_sub_le n hβ hβ₂ C hC b hb.1 hb.2.1 hb.2.2
      _ ≤ ∑ _c ∈ C, 3 * ∑' x : Site, twoPoint β₂ x := by
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun c _ ↦ sum_bonds_sub_le_three_mul_tsum_cov _ _
            (twoPoint_nonneg β₂ (hβ.trans hβ₂)) hχ c
      _ = 3 * C.card * ∑' x : Site, twoPoint β₂ x := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

end Ising3D

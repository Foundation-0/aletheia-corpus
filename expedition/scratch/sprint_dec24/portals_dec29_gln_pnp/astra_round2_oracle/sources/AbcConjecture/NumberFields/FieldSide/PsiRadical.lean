import AbcConjecture.NumberFields.FieldSide.Statements

noncomputable section
namespace AbcNumberFields.F
open NumberField Module IsDedekindDomain Height

variable {F : Type} [Field F] [NumberField F]

theorem one_lt_valuation_inv {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (h : v.valuation F x < 1) : 1 < v.valuation F x⁻¹ := by
  rw [map_inv₀]
  by_contra hle
  push Not at hle
  have h1 : v.valuation F x * (v.valuation F x)⁻¹ = 1 :=
    mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hx)
  have h2 : v.valuation F x * (v.valuation F x)⁻¹ ≤ v.valuation F x * 1 := by gcongr
  rw [h1, mul_one] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h2 h)

theorem finitePlace_mk_injective :
    Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F) := by
  intro a b h
  have := congrArg FinitePlace.maximalIdeal h
  rwa [FinitePlace.maximalIdeal_mk, FinitePlace.maximalIdeal_mk] at this

theorem finite_setOf_valuation_ne_one {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset ?_
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq]
  rcases lt_or_gt_of_ne hv with h | h
  · exact Or.inr (one_lt_valuation_inv hx h)
  · exact Or.inl h

theorem absNorm_le_finitePlace_inv {x : F} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (hv : v.valuation F x < 1) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ FinitePlace.mk v x⁻¹ := by
  have hne : v.valuation F x⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).mpr (inv_ne_zero hx)
  have hgt : 1 < v.valuation F x⁻¹ := one_lt_valuation_inv hx hv
  have hu : 1 < WithZero.unzero hne := by
    rw [← WithZero.coe_lt_coe, WithZero.coe_unzero]
    simpa using hgt
  have hn : (1 : ℤ) ≤ Multiplicative.toAdd (WithZero.unzero hne) := by
    have := Multiplicative.toAdd_lt.mpr hu
    simp only [toAdd_one] at this
    omega
  have hN : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hne]
  push_cast
  calc (Ideal.absNorm v.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
    _ ≤ _ := zpow_le_zpow_right₀ hN hn

theorem finsum_log_absNorm_le_logHeight₁ {y : F} (hy : y ≠ 0) :
    ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}, Real.log (Ideal.absNorm v.asIdeal : ℝ)
      ≤ logHeight₁ y := by
  classical
  have hS : {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
    (finite_setOf_valuation_ne_one hy).subset (fun v hv => ne_of_lt hv)
  have hz0 : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hf1 : ∀ w : FinitePlace F, 1 ≤ max (w y⁻¹) 1 := fun w => le_max_right _ _
  have hfin : (Function.mulSupport fun w : FinitePlace F => max (w y⁻¹) 1).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hz0).subset ?_
    intro w hw
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    simp [h]
  have hinj : Set.InjOn (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F)
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1} := finitePlace_mk_injective.injOn
  have hprod : (∏ᶠ w : FinitePlace F, max (w y⁻¹) 1) =
      ∏ w ∈ hS.toFinset.image FinitePlace.mk ∪ hfin.toFinset, max (w y⁻¹) 1 := by
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro w hw
    simp only [Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
    exact Or.inr hw
  calc ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}, Real.log (Ideal.absNorm v.asIdeal : ℝ)
      = ∑ v ∈ hS.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
        finsum_mem_eq_finite_toFinset_sum _ hS
    _ ≤ ∑ v ∈ hS.toFinset, Real.log (max (FinitePlace.mk v y⁻¹) 1) := by
        apply Finset.sum_le_sum
        intro v hv
        have hvS : v.valuation F y < 1 := hS.mem_toFinset.mp hv
        have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
          exact_mod_cast Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
        exact Real.log_le_log hN ((absNorm_le_finitePlace_inv hy v hvS).trans (le_max_left _ _))
    _ = ∑ w ∈ hS.toFinset.image FinitePlace.mk, Real.log (max (w y⁻¹) 1) := by
        rw [Finset.sum_image]
        intro a ha b hb h
        exact hinj (hS.mem_toFinset.mp ha) (hS.mem_toFinset.mp hb) h
    _ ≤ ∑ w ∈ hS.toFinset.image FinitePlace.mk ∪ hfin.toFinset, Real.log (max (w y⁻¹) 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun w _ _ => Real.log_nonneg (hf1 w))
    _ = Real.log (∏ᶠ w : FinitePlace F, max (w y⁻¹) 1) := by
        rw [hprod, Real.log_prod]
        intro w _
        exact (lt_of_lt_of_le zero_lt_one (hf1 w)).ne'
    _ ≤ logHeight₁ y := by
        rw [← logHeight₁_inv y]
        show _ ≤ Real.log (mulHeight₁ y⁻¹)
        rw [NumberField.mulHeight₁_eq]
        have hA : 1 ≤ ∏ v : InfinitePlace F, max (v y⁻¹) 1 ^ v.mult :=
          Finset.prod_induction _ (fun a => 1 ≤ a) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
            le_rfl (fun v _ => one_le_pow₀ (le_max_right _ _))
        have hB : 0 < ∏ᶠ w : FinitePlace F, max (w y⁻¹) 1 := by
          rw [hprod]
          exact Finset.prod_pos (fun w _ => lt_of_lt_of_le zero_lt_one (hf1 w))
        exact Real.log_le_log hB (le_mul_of_one_le_left hB.le hA)

theorem psi_support_subset {X : F} (hX1' : 1 + X ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (h : v.valuation F (psi X) ≠ 1 ∨ v.valuation F (psi X - 1) ≠ 1) :
    (v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1) ∨ v.valuation F (2 * (1 + X)) < 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨hX, hX1⟩, h2X⟩ := hc
  have h2le : v.valuation F 2 ≤ 1 := by
    have := (v.valuation F).map_add 1 1
    rwa [map_one, max_self, one_add_one_eq_two] at this
  have h1Xle : v.valuation F (1 + X) ≤ 1 := by
    have := (v.valuation F).map_add 1 X
    rwa [map_one, hX, max_self] at this
  rw [map_mul] at h2X
  have h2 : v.valuation F 2 = 1 := le_antisymm h2le (h2X.trans (mul_le_of_le_one_right' h1Xle))
  have h1X : v.valuation F (1 + X) = 1 := by
    refine le_antisymm h1Xle ?_
    rw [h2, one_mul] at h2X
    exact h2X
  have e1 : psi X = 2 * 2 * X / (1 + X) ^ 2 := by unfold psi; norm_num
  have e2 : psi X - 1 = -((X - 1) ^ 2) / (1 + X) ^ 2 := by unfold psi; field_simp; ring
  rcases h with h | h
  · apply h
    rw [e1, map_div₀, map_mul, map_mul, map_pow, h2, hX, h1X]
    simp
  · apply h
    rw [e2, map_div₀, Valuation.map_neg, map_pow, map_pow, hX1, h1X]
    simp

theorem psiRadical : PsiRadical := by
  intro F _ _ X hX0 hX1 hXm1
  classical
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have h1X : 1 + X ≠ 0 := fun h => hXm1 (by linear_combination h)
  have hX10 : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have hu0 : (2 : F) * (1 + X) ≠ 0 := mul_ne_zero two_ne_zero h1X
  have hfX : {v : HeightOneSpectrum (𝓞 F) | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1}.Finite :=
    ((finite_setOf_valuation_ne_one hX0).union (finite_setOf_valuation_ne_one hX10)).subset
      (fun v hv => hv)
  have hfT : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (2 * (1 + X)) < 1}.Finite :=
    (finite_setOf_valuation_ne_one hu0).subset (fun v hv => ne_of_lt hv)
  have hsub : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (psi X) ≠ 1 ∨ v.valuation F (psi X - 1) ≠ 1} ⊆
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1} ∪
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F (2 * (1 + X)) < 1} :=
    fun v hv => psi_support_subset h1X v hv
  have hfψ := (hfX.union hfT).subset hsub
  have hT := finsum_log_absNorm_le_logHeight₁ hu0
  have tw : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have hh1 : logHeight₁ (1 + X) ≤ finrank ℚ F * Real.log 2 + logHeight₁ X := by
    have := logHeight₁_add_le (1 : F) X
    rw [logHeight₁_one, tw] at this
    linarith
  have hh2 : logHeight₁ (2 : F) ≤ finrank ℚ F * Real.log 2 := by
    have e : (2 : F) = 1 + 1 := by norm_num
    have := logHeight₁_add_le (1 : F) 1
    rw [logHeight₁_one, tw] at this
    rw [e]
    linarith
  have hh3 := logHeight₁_mul_le (2 : F) (1 + X)
  have hlog : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hdl : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F := mul_le_of_le_one_right hd.le hlog.le
  have hg : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    fun v => Real.log_natCast_nonneg _
  have key : ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (psi X) ≠ 1 ∨ v.valuation F (psi X - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ) +
      ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (2 * (1 + X)) < 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfψ, finsum_mem_eq_finite_toFinset_sum _ hfX,
      finsum_mem_eq_finite_toFinset_sum _ hfT]
    have hu := Finset.sum_union_inter (s₁ := hfX.toFinset) (s₂ := hfT.toFinset)
      (f := fun v : HeightOneSpectrum (𝓞 F) => Real.log (Ideal.absNorm v.asIdeal : ℝ))
    have h0 : 0 ≤ ∑ v ∈ hfX.toFinset ∩ hfT.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
      Finset.sum_nonneg (fun v _ => hg v)
    have hle : ∑ v ∈ hfψ.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        ∑ v ∈ hfX.toFinset ∪ hfT.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hg v)
      intro v hv
      rw [Set.Finite.mem_toFinset] at hv
      rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact hsub hv
    linarith
  unfold AbcVojtaHyperbolicity.normalizedLogRadical AbcVojtaHyperbolicity.ht
  change (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (psi X) ≠ 1 ∨ v.valuation F (psi X - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F ≤
      (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F + logHeight₁ X / finrank ℚ F + 2
  rw [← add_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end AbcNumberFields.F

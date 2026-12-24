/- Reading edition
Shows how binary polynomial automorphisms act on rational points and transfer lattice
divisibility, structural alternatives and power-saving counting estimates under
appropriate hypotheses.
-/

module

public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section

namespace ArithmeticCore.Deduction2.BinaryValues2

open MvPolynomial

namespace AutomorphismTransport

theorem ev_automorphism_eq_ev_point_map (σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (f : BinaryPolynomial2) (z : ℚ × ℚ) : ev (σ f) z = ev f (automorphismPointMap σ z) := by
  have h : (aeval ![z.1, z.2]).comp (σ : BinaryPolynomial2 →ₐ[ℚ] BinaryPolynomial2) =
      aeval ![ev (σ (X 0)) z, ev (σ (X 1)) z] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ev]
  have := congrArg (fun φ : BinaryPolynomial2 →ₐ[ℚ] ℚ => φ f) h
  simpa [ev, automorphismPointMap] using this

theorem point_map_trans (σ τ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (z : ℚ × ℚ) :
    automorphismPointMap (σ.trans τ) z = automorphismPointMap σ (automorphismPointMap τ z) := by
  change (ev (τ (σ (X 0))) z, ev (τ (σ (X 1))) z) =
    (ev (σ (X 0)) (automorphismPointMap τ z), ev (σ (X 1)) (automorphismPointMap τ z))
  rw [ev_automorphism_eq_ev_point_map τ (σ (X 0)) z, ev_automorphism_eq_ev_point_map τ (σ (X 1)) z]

theorem point_map_symm_apply (σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (z : ℚ × ℚ) : automorphismPointMap σ.symm (automorphismPointMap σ z) = z := by
  change (ev (σ.symm (X 0)) (automorphismPointMap σ z), ev (σ.symm (X 1)) (automorphismPointMap σ z)) = z
  rw [← ev_automorphism_eq_ev_point_map, ← ev_automorphism_eq_ev_point_map]
  simp [ev]

theorem point_map_apply_symm (σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (z : ℚ × ℚ) : automorphismPointMap σ (automorphismPointMap σ.symm z) = z := by
  simpa using point_map_symm_apply σ.symm z

theorem automorphism_map_const (σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (c : ℚ) : σ (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact σ.commutes c

theorem constant_coeff_image_variable_eq_zero (σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (h0 : automorphismPointMap σ 0 = 0) (i : Fin 2) :
    constantCoeff (σ (X i)) = 0 := by
  have hz : (![(0 : ℚ), 0] : Fin 2 → ℚ) = 0 := by
    funext j
    fin_cases j <;> rfl
  fin_cases i
  · have := congrArg Prod.fst h0
    simpa [automorphismPointMap, ev, hz, eval_zero] using this
  · have := congrArg Prod.snd h0
    simpa [automorphismPointMap, ev, hz, eval_zero] using this

theorem eval_divisible_on_sublattice (p : BinaryPolynomial2) (hp : constantCoeff p = 0) (M : ℤ) (hM : 0 < M) :
    ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 →
      ∃ w : ℤ, M ∣ w ∧ ev p ((z.1 : ℚ), (z.2 : ℚ)) = w := by
  set D : ℤ := ∏ m ∈ p.support, ((p.coeff m).den : ℤ)
  have hD0 : 0 < D := Finset.prod_pos fun m _ => by exact_mod_cast (p.coeff m).pos
  refine ⟨M * D, mul_pos hM hD0, fun z h1 h2 => ?_⟩
  set zVec : Fin 2 → ℤ := ![z.1, z.2]
  have hDvd : ∀ i, M * D ∣ zVec i := by
    intro i
    fin_cases i
    · exact h1
    · exact h2
  set Z : (Fin 2 →₀ ℕ) → ℤ := fun m => ∏ i, zVec i ^ m i
  have hc0 : p.coeff 0 = 0 := by
    rw [← hp, constantCoeff_eq]
  have hDenDvd : ∀ m ∈ p.support, ((p.coeff m).den : ℤ) * M ∣ Z m := by
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (mem_support_iff.mp hm) hc0
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by simpa using Finsupp.ne_iff.mp hm0
    have hden : ((p.coeff m).den : ℤ) * M ∣ M * D := by
      rw [mul_comm]
      exact mul_dvd_mul_left M (Finset.dvd_prod_of_mem _ hm)
    exact hden.trans ((hDvd i).trans ((dvd_pow_self (zVec i) hi).trans
      (Finset.dvd_prod_of_mem (fun j => zVec j ^ m j) (Finset.mem_univ i))))
  refine ⟨∑ m ∈ p.support, (p.coeff m).num * (Z m / (p.coeff m).den),
    Finset.dvd_sum fun m hm => ?_, ?_⟩
  · exact Dvd.dvd.mul_left (Int.dvd_div_of_mul_dvd (hDenDvd m hm)) _
  · have hcast : ![(z.1 : ℚ), (z.2 : ℚ)] = fun i => (zVec i : ℚ) := by
      funext i
      fin_cases i <;> simp [zVec]
    rw [ev, hcast, eval_eq', Int.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Int.cast_mul, Int.cast_div ((dvd_mul_right _ _).trans (hDenDvd m hm))
      (by exact_mod_cast (p.coeff m).den_nz)]
    simp only [Z, Int.cast_prod, Int.cast_pow]
    conv_lhs => rw [← Rat.num_div_den (p.coeff m)]
    push_cast
    ring

theorem exists_sublattice_mapping_into_sublattice (σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (h0 : automorphismPointMap σ 0 = 0) (M : ℤ) (hM : 0 < M) :
    ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 → ∃ w : ℤ × ℤ, M ∣ w.1 ∧ M ∣ w.2 ∧
      automorphismPointMap σ ((z.1 : ℚ), (z.2 : ℚ)) = ((w.1 : ℚ), (w.2 : ℚ)) := by
  obtain ⟨A, hA, hA'⟩ := eval_divisible_on_sublattice (σ (X 0)) (constant_coeff_image_variable_eq_zero σ h0 0) M hM
  obtain ⟨B, hB, hB'⟩ := eval_divisible_on_sublattice (σ (X 1)) (constant_coeff_image_variable_eq_zero σ h0 1) M hM
  refine ⟨A * B, mul_pos hA hB, fun z h1 h2 => ?_⟩
  obtain ⟨a, ha, hASpec⟩ := hA' z ((dvd_mul_right A B).trans h1) ((dvd_mul_right A B).trans h2)
  obtain ⟨b, hb, hBSpec⟩ := hB' z ((dvd_mul_left B A).trans h1) ((dvd_mul_left B A).trans h2)
  exact ⟨(a, b), ha, hb, Prod.ext hASpec hBSpec⟩

theorem bounded_below_preimage (σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (h0 : automorphismPointMap σ 0 = 0) (f : BinaryPolynomial2) (S : Set (ℚ × ℚ))
    (h : BoundedBelowOnSublattice f S) : BoundedBelowOnSublattice (σ f) (automorphismPointMap σ ⁻¹' S) := by
  obtain ⟨M, b, hM, hb⟩ := h
  obtain ⟨M', hM', hL⟩ := exists_sublattice_mapping_into_sublattice σ h0 M hM
  refine ⟨M', b, hM', fun z hz h1 h2 => ?_⟩
  obtain ⟨w, hw1, hw2, hw⟩ := hL z h1 h2
  have hWMem : ((w.1 : ℚ), (w.2 : ℚ)) ∈ S := by
    rw [← hw]
    exact hz
  calc b ≤ val f w := hb w hWMem hw1 hw2
    _ = val (σ f) z := by rw [val, val, ev_automorphism_eq_ev_point_map, hw]

theorem special_form_of_automorphism (σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (f : BinaryPolynomial2) (h : IsCompositeOrQuadraticNorm (σ f)) : IsCompositeOrQuadraticNorm f := by
  have hf : f = σ.symm (σ f) := (σ.symm_apply_apply f).symm
  rcases h with ⟨P, Q, hP, h⟩ | ⟨u, v, Δ, c, e, hΔ, h⟩
  · refine Or.inl ⟨P, σ.symm Q, hP, ?_⟩
    conv_lhs => rw [hf]
    rw [h, Polynomial.aeval_algHom_apply]
  · refine Or.inr ⟨σ.symm u, σ.symm v, Δ, c, e, hΔ, ?_⟩
    conv_lhs => rw [hf]
    rw [h]
    simp [automorphism_map_const]

theorem separated_quadratic_of_automorphism (σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (h0 : automorphismPointMap σ 0 = 0) (f : BinaryPolynomial2) (h : HasQuadraticNormalForm (σ f)) :
    HasQuadraticNormalForm f := by
  obtain ⟨τ, c, b, g, hτ, h⟩ := h
  refine ⟨σ.trans τ, c, b, g, ?_, ?_⟩
  · rw [point_map_trans, hτ, h0]
  · rw [AlgEquiv.trans_apply]
    exact h

theorem linear_ray_family_of_automorphism_preimage (σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (h0 : automorphismPointMap σ 0 = 0) (f : BinaryPolynomial2) (S : Set (ℚ × ℚ))
    (h : HasLinearRayFamily (σ f) (automorphismPointMap σ ⁻¹' S)) : HasLinearRayFamily f S := by
  obtain ⟨τ, c₀, hτ, hC0Spec, hS⟩ := h
  refine ⟨σ.trans τ, c₀, ?_, ?_, fun c hc => ?_⟩
  · rw [point_map_trans, hτ, h0]
  · rw [AlgEquiv.trans_apply]
    exact hC0Spec
  · obtain ⟨t₀, ht⟩ := hS c hc
    exact ⟨t₀, fun t htLarge => by
      rw [point_map_trans]
      exact ht t htLarge⟩

theorem sector_exceptional_case_of_automorphism (σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (h0 : automorphismPointMap σ 0 = 0) (f : BinaryPolynomial2) (S : Set (ℚ × ℚ))
    (h : SectorExceptionalCase (σ f) (automorphismPointMap σ ⁻¹' S)) : SectorExceptionalCase f S := by
  rcases h with h | h | ⟨hq, hb⟩
  · exact Or.inl (linear_ray_family_of_automorphism_preimage σ h0 f S h)
  · exact Or.inr (Or.inl (special_form_of_automorphism σ f h))
  · exact Or.inr (Or.inr ⟨separated_quadratic_of_automorphism σ h0 f hq, fun hB => hb (bounded_below_preimage σ h0 f S hB)⟩)

theorem power_saving_image (σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2) (f : BinaryPolynomial2) (S : Set (ℚ × ℚ))
    (hint : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, automorphismPointMap σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)))
    (h : HasPowerSavingCount (σ f) S) : HasPowerSavingCount f (automorphismPointMap σ '' S) := by
  obtain ⟨H, δ, C, hH, hδ, hC⟩ := h
  choose g hg using hint
  have hinv : ∀ z : ℤ × ℤ,
      (((g z).1 : ℚ), ((g z).2 : ℚ)) = automorphismPointMap σ.symm ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z
    rw [← hg z, point_map_symm_apply]
  have hinj : Function.Injective g := by
    intro z z' e
    have := hg z
    rw [e, hg z'] at this
    exact Prod.ext (by simpa using (congrArg Prod.fst this).symm)
      (by simpa using (congrArg Prod.snd this).symm)
  have hSymmNe : σ.symm H ≠ 0 := fun e => hH (by simpa using congrArg σ e)
  refine ⟨σ.symm H, δ, C, hSymmNe, hδ, fun N hN T hT => ?_⟩
  rw [← Finset.card_image_of_injective T hinj]
  refine hC N hN _ fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨⟨s, hs, hs'⟩, hzLeft, hzRight⟩ := hT z hz
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv, ← hs', point_map_symm_apply]
    exact hs
  · rw [val, hinv, ← ev_automorphism_eq_ev_point_map]
    exact hzLeft
  · rw [val, ev_automorphism_eq_ev_point_map, hg z]
    exact hzRight

end AutomorphismTransport

theorem coordinate_change_transport2 : CoordinateChangeTransport := by
  intro σ f S h0
  exact ⟨AutomorphismTransport.ev_automorphism_eq_ev_point_map σ f,
    Function.bijective_iff_has_inverse.mpr
      ⟨automorphismPointMap σ.symm, AutomorphismTransport.point_map_symm_apply σ, AutomorphismTransport.point_map_apply_symm σ⟩,
    AutomorphismTransport.exists_sublattice_mapping_into_sublattice σ h0, AutomorphismTransport.special_form_of_automorphism σ f, AutomorphismTransport.separated_quadratic_of_automorphism σ h0 f,
    AutomorphismTransport.sector_exceptional_case_of_automorphism σ h0 f S, AutomorphismTransport.power_saving_image σ f S⟩

end ArithmeticCore.Deduction2.BinaryValues2

import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Filtration

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount

open MvPowerSeries IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor IsogenyEstimate.TranscendenceArgument.MinimalPrimeChain

noncomputable section

theorem rows_surj {m : ℕ} (u : Fin m → Fin 4 → ℂ) (hli : LinearIndependent ℂ u) (t : Fin m → ℂ) :
    ∃ d : Fin 4 → ℂ, ∀ k, ∑ i, u k i * d i = t k := by
  set U : Matrix (Fin m) (Fin 4) ℂ := Matrix.of u with hU
  have hrank : U.rank = m := by
    rw [Matrix.rank_eq_finrank_span_row]
    have : Set.range U.row = Set.range u := rfl
    rw [this, finrank_span_eq_card hli, Fintype.card_fin]
  have htop : LinearMap.range U.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  obtain ⟨d, hd⟩ := LinearMap.range_eq_top.mp htop t
  refine ⟨d, fun k => ?_⟩
  have := congrFun hd k
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, U] using this

variable {l : ℂ} (Λ : Lat l) {m : ℕ}

theorem lin_ell (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4) (k : Fin m) (c : ℂ) :
    coeff (Finsupp.single k 1) (Phi Λ u w (xv i - MvPolynomial.C c)) =
      u k i * PeriodPair.derivWeierstrassP (Λ.blk i) (w i) := by
  rw [lin_Phi, map_sub, directionalDerivation_abscissa, show (MvPolynomial.C c : Pol) = algebraMap ℂ Pol c from rfl,
    Derivation.map_algebraMap, sub_zero, map_smul, map_mul, yv, MvPolynomial.aeval_X, psi_y]
  simp only [Lat.yz, smul_eq_mul, map_ofNat]
  ring

theorem const_ell (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4) :
    constantCoeff (Phi Λ u w (xv i - MvPolynomial.C (Λ.xz i (w i)))) = 0 := by
  rw [const_Phi, map_sub, xv, MvPolynomial.aeval_X, psi_x, MvPolynomial.aeval_C]
  simp

theorem span_ell (hinj : WeierstrassPairInjective) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ cS J) (hli : LinearIndependent ℂ u) (w : Fin 4 → ℂ)
    (hw : ∀ i ∈ J, 2 * w i ∉ (Λ.blk i).lattice) :
    ∀ r ∈ mS m, ∃ c : Fin 4 → ℂ,
      r - ∑ i ∈ J, c i • Phi Λ u w (xv i - MvPolynomial.C (Λ.xz i (w i))) ∈ mS m ^ 2 := by
  intro r hr
  obtain ⟨d, hd⟩ := rows_surj u hli (fun k => coeff (Finsupp.single k 1) r)
  refine ⟨fun i => d i / PeriodPair.derivWeierstrassP (Λ.blk i) (w i), mem_sq _ ?_ ?_⟩
  · have hz : ∀ (c : ℂ) (i : Fin 4),
        constantCoeff (c • Phi Λ u w (xv i - MvPolynomial.C (Λ.xz i (w i)))) = 0 := fun c i => by
      rw [smul_eq_C_mul, map_mul, const_ell, mul_zero]
    rw [map_sub, map_sum]
    simp only [hz, Finset.sum_const_zero, sub_zero]
    exact hr
  · intro k
    rw [map_sub, map_sum]
    simp only [coeff_smul, lin_ell]
    have h1 : ∑ i ∈ J, d i / PeriodPair.derivWeierstrassP (Λ.blk i) (w i) *
        (u k i * PeriodPair.derivWeierstrassP (Λ.blk i) (w i)) = ∑ i ∈ J, u k i * d i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := derivWeierstrassP_ne_zero_of_two_mul_notMem hinj _ _ (hw i hi)
      field_simp
    have h2 : ∑ i ∈ J, u k i * d i = ∑ i, u k i * d i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [hu k i hi, zero_mul]
    rw [h1, h2, hd k, sub_self]

theorem loc_reach (hinj : WeierstrassPairInjective) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ cS J) (hli : LinearIndependent ℂ u) (w : Fin 4 → ℂ)
    (hw : ∀ i ∈ J, 2 * w i ∉ (Λ.blk i).lattice) :
    ∀ (n : ℕ) (f : MvPowerSeries (Fin m) ℂ), ∃ q ∈ MonomialFiltration J (2 * n), f - Phi Λ u w q ∈ mS m ^ n :=
  loc_onto (Phi Λ u w) (Phi_smul Λ u w) (MonomialFiltration J) (one_mem_monomialFiltration J) (monotone_Om J) (mul_mem_monomialFiltration J) J
    (fun i => xv i - MvPolynomial.C (Λ.xz i (w i)))
    (fun i hi => Submodule.sub_mem _ (xv_mem_Om_two J i hi) (C_mem_monomialFiltration J 2 _))
    (fun i _ => RingHom.mem_ker.mpr (const_ell Λ u w i))
    (span_ell Λ hinj J u hu hli w hw)

theorem base_onto (hinj : WeierstrassPairInjective) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ cS J) (hli : LinearIndependent ℂ u) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) (hΓJ : ∀ γ ∈ Γ, γ ∈ cS J)
    (hdist : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ CoordinateSublattice Λ J → γ = γ')
    (h2 : ∀ γ ∈ Γ, ∀ i ∈ J, 2 * (p1 i + γ i) ∉ (Λ.blk i).lattice) (n : ℕ)
    (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) :
    ∃ q ∈ MonomialFiltration J (2 * n + 3 * n * Γ.card), ∀ γ ∈ Γ, t γ - Phi Λ u (p1 + γ) q ∈ mS m ^ n := by
  classical
  have hsep : ∀ γ γ' : Fin 4 → ℂ, ∃ g ∈ MonomialFiltration J 3, γ ∈ Γ → γ' ∈ Γ → γ ≠ γ' →
      Phi Λ u (p1 + γ') g ∈ mS m ∧ constantCoeff (Phi Λ u (p1 + γ) g) = 1 := by
    intro γ γ'
    by_cases hc : γ ∈ Γ ∧ γ' ∈ Γ ∧ γ ≠ γ'
    · obtain ⟨i, hi, hxy⟩ := sep_points Λ hinj J p1 γ γ' (hΓJ γ hc.1) (hΓJ γ' hc.2.1)
        (fun i hi => not_mem_of_two _ _ (h2 γ hc.1 i hi))
        (fun i hi => not_mem_of_two _ _ (h2 γ' hc.2.1 i hi)) (hdist γ hc.1 γ' hc.2.1) hc.2.2
      have key : ∃ V ∈ MonomialFiltration J 3, MvPolynomial.aeval (Λ.psi (p1 + γ)) V ≠
          MvPolynomial.aeval (Λ.psi (p1 + γ')) V := by
        rcases hxy with h | h
        · refine ⟨xv i, monotone_Om J (by norm_num) (xv_mem_Om_two J i hi), ?_⟩
          rw [xv, MvPolynomial.aeval_X, MvPolynomial.aeval_X, psi_x, psi_x]
          exact h
        · refine ⟨yv i, yv_mem_Om_three J i hi, ?_⟩
          rw [yv, MvPolynomial.aeval_X, MvPolynomial.aeval_X, psi_y, psi_y]
          exact h
      obtain ⟨V, hV, hne⟩ := key
      set a := MvPolynomial.aeval (Λ.psi (p1 + γ)) V with ha
      set b := MvPolynomial.aeval (Λ.psi (p1 + γ')) V with hb
      refine ⟨MvPolynomial.C (a - b)⁻¹ * (V - MvPolynomial.C b), ?_, fun _ _ _ => ⟨?_, ?_⟩⟩
      · have := mul_mem_monomialFiltration J 0 3 (MvPolynomial.C (a - b)⁻¹) (V - MvPolynomial.C b) (C_mem_monomialFiltration J 0 _)
          (Submodule.sub_mem _ hV (C_mem_monomialFiltration J 3 b))
        simpa using this
      · show _ ∈ RingHom.ker constantCoeff
        rw [RingHom.mem_ker, const_Phi, map_mul, map_sub, MvPolynomial.aeval_C,
          MvPolynomial.aeval_C, ← hb]
        simp
      · rw [const_Phi, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← ha]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr hne)
    · exact ⟨1, monotone_Om J (Nat.zero_le 3) (one_mem_monomialFiltration J), fun h1 h2' h3 => absurd ⟨h1, h2', h3⟩ hc⟩
  choose G hGm hG using hsep
  set e : (Fin 4 → ℂ) → Pol := fun γ => ∏ γ' ∈ Γ.erase γ, G γ γ' ^ n with he
  have he_mem : ∀ γ, e γ ∈ MonomialFiltration J (3 * n * Γ.card) := by
    intro γ
    have := prod_mem_monomialFiltration J (3 * n) (Γ.erase γ) _ (fun γ' _ => pow_mem_monomialFiltration J 3 _ (hGm γ γ') n)
    exact monotone_Om J (Nat.mul_le_mul_left _ (Finset.card_erase_le)) this
  have he_far : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → Phi Λ u (p1 + γ') (e γ) ∈ mS m ^ n := by
    intro γ hγ γ' hγ' hne
    have hmem : γ' ∈ Γ.erase γ := Finset.mem_erase.mpr ⟨hne.symm, hγ'⟩
    rw [he]
    simp only
    rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
    refine Ideal.mul_mem_right _ _ ?_
    rw [map_pow]
    exact Ideal.pow_mem_pow (hG γ γ' hγ hγ' hne).1 n
  have he_unit : ∀ γ ∈ Γ, IsUnit (Phi Λ u (p1 + γ) (e γ)) := by
    intro γ hγ
    refine isUnit_iff_constantCoeff.mpr ?_
    rw [he]
    simp only
    rw [map_prod, map_prod, Finset.prod_eq_one]
    · exact isUnit_one
    · intro γ' hγ'
      rw [map_pow, map_pow, (hG γ γ' hγ (Finset.mem_of_mem_erase hγ')
        (Finset.ne_of_mem_erase hγ').symm).2, one_pow]
  have hloc : ∀ γ, ∃ q ∈ MonomialFiltration J (2 * n), γ ∈ Γ →
      t γ - Phi Λ u (p1 + γ) q * Phi Λ u (p1 + γ) (e γ) ∈ mS m ^ n := by
    intro γ
    by_cases hγ : γ ∈ Γ
    · have hU := he_unit γ hγ
      obtain ⟨q, hq, hqm⟩ := loc_reach Λ hinj J u hu hli (p1 + γ) (fun i hi => h2 γ hγ i hi) n
        (t γ * ↑hU.unit⁻¹)
      refine ⟨q, hq, fun _ => ?_⟩
      have : t γ - Phi Λ u (p1 + γ) q * Phi Λ u (p1 + γ) (e γ) =
          (t γ * ↑hU.unit⁻¹ - Phi Λ u (p1 + γ) q) * Phi Λ u (p1 + γ) (e γ) := by
        rw [sub_mul, mul_assoc, IsUnit.val_inv_mul, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ hqm
    · exact ⟨0, Submodule.zero_mem _, fun h => absurd h hγ⟩
  choose Q hQm hQ using hloc
  refine ⟨∑ γ0 ∈ Γ, Q γ0 * e γ0, Submodule.sum_mem _ fun γ0 _ =>
    mul_mem_monomialFiltration J _ _ _ _ (hQm γ0) (he_mem γ0), fun γ hγ => ?_⟩
  rw [map_sum, ← Finset.add_sum_erase _ _ hγ, map_mul]
  rw [show ∀ x y z : MvPowerSeries (Fin m) ℂ, x - (y + z) = (x - y) - z from fun x y z => by ring]
  refine Ideal.sub_mem _ (hQ γ hγ) (Ideal.sum_mem _ fun γ0 hγ0 => ?_)
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (he_far γ0 (Finset.mem_of_mem_erase hγ0) γ hγ
    (Finset.ne_of_mem_erase hγ0))

end

end IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount

/- Reading edition
Combines invariance of theta ratios under torsion-fixing automorphisms with descent of
inertia-fixed norms to obtain theta ratio norm control.
-/

import P.Periods.G.GoodReductionAndThetaIntegrality
import P.AdditionalResults.T.ThetaNormRatioBound
import P.AdditionalResults.R.RationalLatticeResiduesAndCharacters
import P.AdditionalResults.U.UltrametricThetaNormMax
import P.AdditionalResults.P.PadicNormDescentViaRootsOfUnity
import P.AdditionalResults.C.CoprimeFactorPowerDivisibility
import P.AdditionalResults.C.CountableCoverOfGaloisStabilizers
import P.AdditionalResults.A.AbstractThetaCharacterAndTorsionPhase
import P.AdditionalResults.A.AlgebraicLiftsOfRationalExponentials
import P.AdditionalResults.C.ComplexEmbeddingsAndFixedElements

namespace PeriodLatticeRealization

open AbelianVarietyGalois Transcendence.K Torsion5

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem exists_preimage_norm_eq {p : ℕ} [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p) {e : AlgNumbers →+* ℂ} (L : ComplexSubfield)
    [NumberField L] {x : ℂ} (h : ∀ (σ : RingAut ℂ) (s : absoluteGaloisGroup L), (∀ z, σ (e z) = e (s.1 z)) → ActsByResiduePower ι 1 s.1 → σ x = x) :
    ∃ y, e y = x ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
  obtain ⟨n, y, hy⟩ := mem_base_of_galois_fixed 1 e.fieldRange fun σ o => h σ 1 (fun z => o _ ⟨z, rfl⟩) fun z _ => by simp
  rw [one_pow, pow_one] at hy
  have := ThetaArithmetic.T.countable_algebraic_numbers
  refine ⟨y, hy, AbelianVarietyArithmetic.ArithmeticAuxiliaries.norm_descent_of_galois_fixed L p ι y fun s hs => e.injective ?_⟩
  obtain ⟨σ, hσ⟩ := exists_complex_aut_of_embeddings e (e.comp s.1.toRingHom)
  exact (hσ y).symm.trans (hy ▸ h σ s hσ hs)

theorem ArithmeticThetaSystem.galois_fixes_theta_ratio (X : ArithmeticThetaSystem g k Γ) {σ : Γ} {m : ℕ} (m₀ : m ≠ 0)
    (fix : ∀ y, (2 * (2 ^ 2 * k ^ 2 * m) ^ 2) • y = 0 → X.action σ y = y) {a b : RatCharSpace (Fin g)} (ha : m • a ∈ intLattice _)
    (hb : m • b ∈ intLattice _) : σ.1 (thetaChar X.Ω (withTensor a) / thetaChar X.Ω (withTensor b)) = thetaChar X.Ω (withTensor a) / thetaChar X.Ω (withTensor b) := by
  have k₀ := X.ne_zero
  have n₀ : 2 ^ 2 * k ^ 2 * m ≠ 0 := by positivity
  have dual : IsScaledDualVector X.lattice 2 0 := fun _ _ => ⟨0, by simp [hyPolar]⟩
  obtain ⟨d, d₀, hd⟩ := exists_eigenvalue_of_fixing_torsion (X := X) (σ := σ) two_ne_zero even_two fun y hy => fix y (by
    rw [mul_pow _ m, ← mul_assoc, mul_comm, mul_smul, hy, smul_zero])
  have value {a : RatCharSpace (Fin g)} (ha : m • a ∈ intLattice _) : σ.1 (thetaChar X.Ω (withTensor a)) = d * thetaChar X.Ω (withTensor a) := by
    obtain ⟨c, rfl⟩ := Jacobian2.exists_nsmul_preimage two_ne_zero a
    have mem : (2 ^ 2 * k ^ 2 * m) • c ∈ X.lattice := nsmul_mem_of_dvd2 (m := k * (m * 2))
      (by simpa only [mul_smul] using X.exponent _ ha) ⟨2 * k, by ring⟩
    simpa [scaledTranslatedTheta, translateWitt, sym, withTensor_zero, PiIExponential.ex_zero, withTensor_nsmul2, -nsmul_eq_mul] using conj_eval_of_section (a' := c)
      ((latticeSectionSpace _ _ _).smul_mem d (scaled_theta_is_lattice_section even_two dual)) (hd 0 dual) n₀ mem (fix _ (by
        rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
          nsmul_inv_smul (mul_ne_zero two_ne_zero n₀)]))
  rw [map_div₀, value ha, value hb, mul_div_mul_left _ _ d₀]

private theorem fixed_of_fixed_and_prime_powers {C : Type} [AddCommGroup C] {u : AddMonoid.End C} {A : ℕ} (A₀ : A ≠ 0)
    (h₁ : ∀ y, A • y = 0 → u y = y) (h₂ : ∀ (j : ℕ) y, r ^ j • y = 0 → u y = y) (j : ℕ) (y : C)
    (h : (A * r ^ j) • y = 0) : u y = y := by
  obtain ⟨i, c, hc, d, hd⟩ := ThetaArithmetic.T.CoprimePowerDivisibility.coordinateSubmodule (r := r) A A₀
  obtain ⟨s, t, one⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (i + j))
  have split : y = s • c • y + t • r ^ (i + j) • y := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, one, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (i + j) (c • y) (by
    rw [smul_smul, show r ^ (i + j) * c = d * (A * r ^ j) by
      rw [pow_add]; linear_combination r ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * r ^ (i + j) = r ^ i * (A * r ^ j) by ring, mul_smul, h, smul_zero])]

theorem theta_ratio_norm_control (hr : 2 ≤ r) : ExistsIntegralThetaScale r := fun K _ e g k X p _ ι nd hDerivExt cont => by
  have k₀ := X.ne_zero
  have r₀ : r ≠ 0 := by omega
  obtain ⟨a₀, c₀⟩ := not_forall.1 (mt (eq_zero_of_vanish_on_rational_points X.siegelProof X.siegelProof.holomorphic) fun z =>
    scaled_theta_translate_ne_zero X.siegelProof one_ne_zero 0 (funext fun a => by simp [scaledTranslatedTheta, translateWitt, z]))
  obtain ⟨m, m₀, hm⟩ := exists_nsmul_mem_intLattice a₀
  have key (N : ℕ) (N₀ : N ≠ 0) : ∃ (L : ComplexSubfield) (_ : NumberField L), ∀ a j, (N * r ^ j) • a ∈ intLattice _ →
      ∃ y, e y = thetaChar X.Ω (withTensor a) / thetaChar X.Ω (withTensor a₀) ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
    have A₀ : 2 * (2 ^ 2 * k ^ 2 * (m * N)) ^ 2 ≠ 0 := by positivity
    obtain ⟨S, fix⟩ := cont _ A₀
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set AlgNumbers)) := IntermediateField.finiteDimensional_adjoin
      fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
    have : NumberField (K ⊔ .adjoin ℚ S : ComplexSubfield) := ⟨⟩
    refine ⟨_, this, fun a j ha => exists_preimage_norm_eq ι _ fun σ s h f => X.galois_fixes_theta_ratio (m := m * (N * r ^ j))
      (σ := ⟨σ, Set.forall_mem_image.2 fun z hz => by rw [h, s.2 z (le_sup_left (a := K) hz)]⟩) (by positivity)
      (fun y hy => fixed_of_fixed_and_prime_powers A₀ (fix _ fun z hz => ?_) (hDerivExt _ _ h f) (2 * j) y
        ((congrArg (· • y) (by ring)).trans hy))
      (nsmul_mem_of_dvd2 ha (dvd_mul_left _ _)) (nsmul_mem_of_dvd2 hm (dvd_mul_right _ _))⟩
    rw [h, s.2 z (le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ hz))]
  choose θ hθ using fun a => show ∃ y, e y = thetaChar X.Ω (withTensor a) / thetaChar X.Ω (withTensor a₀) by
    obtain ⟨N, N₀, hN⟩ := exists_nsmul_mem_intLattice a
    obtain ⟨L, -, h⟩ := key N N₀
    exact (h a 0 (by rwa [pow_zero, mul_one])).imp fun _ => And.left
  have value (a) : thetaChar X.Ω (withTensor a) = thetaChar X.Ω (withTensor a₀) * e (θ a) := by rw [hθ, mul_div_cancel₀ _ c₀]
  obtain ⟨E, hE⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  have hImage : AbstractTheta r (fun t => ι (E t)) fun a => ι (θ a) :=
    AbstractTheta.transfer5 e.injective ι c₀ (by simpa only [hE, ← value] using complex_theta_system X.siegelProof r₀)
  obtain ⟨a₁, z₁, top⟩ := hImage.exists_max_norm_on_every_torsion_coset hr (Jacobian2.padic_norm_nat_eq_one_of_not_dvd nd) (theta_norm_ratio_bounded X.siegelProof hr e value ι) fun N N₀ => by
    obtain ⟨L, _, h⟩ := key N N₀
    refine (RationalLattice.additional_joint_input_proof ι L).imp fun ρ hρ => ⟨hρ.1, fun a j ha => or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨y, hy, w, hw⟩ := h a j ha
    obtain rfl : y = θ a := e.injective (hy.trans (hθ a).symm)
    exact hw ▸ hρ.2 w fun o => z (by simpa [o] using hw)
  have pos := norm_pos_iff.2 z₁
  have ratio (a) : (thetaChar X.Ω (withTensor a₁))⁻¹ * thetaChar X.Ω (withTensor a) = e (θ a / θ a₁) := by
    rw [value a, value a₁, inv_mul_eq_div, mul_div_mul_left _ _ c₀, map_div₀]
  refine ⟨(thetaChar X.Ω (withTensor a₁))⁻¹, ⟨(r : AlgNumbers)⁻¹, mem_padicValuationSubring_iff.2 (by simp [Jacobian2.padic_norm_nat_eq_one_of_not_dvd nd]), by simp⟩,
    fun t => ⟨E t, mem_padicValuationSubring_iff.2 (UltrametricTheta.norm_char_eq_one hImage t).le, hE t⟩, fun a => ⟨one_ne_zero, fun b => ⟨_, mem_padicValuationSubring_iff.2 ?_,
      ((div_one _).trans (ratio _)).symm⟩, ?_⟩⟩
  · rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (top _).1 pos.le
  obtain ⟨b, hb, eq⟩ := (top a).2
  obtain ⟨c, hc⟩ := LatticeResidues.exists_residue_mod_lattice r₀ hb
  have := congrArg norm (hImage.remaining_condition (a + hpq2 c) _ hc)
  rw [add_add_sub_cancel, norm_mul, UltrametricTheta.norm_char_eq_one hImage, one_mul, eq] at this
  have one : ‖ι (θ (a + hpq2 c) / θ a₁)‖ = 1 := by rw [map_div₀, norm_div, ← this, div_self pos.ne']
  refine ⟨c, fun z => ?_, (θ (a + hpq2 c) / θ a₁)⁻¹, mem_padicValuationSubring_iff.2 ?_, by simp only [ratio, map_inv₀, one_div]⟩
  · simp [(map_eq_zero e).1 ((ratio _).symm.trans z)] at one
  · rw [map_inv₀, norm_inv, one, inv_one]

end PeriodLatticeRealization

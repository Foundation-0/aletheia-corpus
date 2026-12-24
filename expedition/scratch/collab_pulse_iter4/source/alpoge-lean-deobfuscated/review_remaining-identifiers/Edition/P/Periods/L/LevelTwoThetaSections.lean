/- Reading edition
Shows twice the rational pairing with half integer characteristics is integral and that
level two theta functions are lattice sections, giving separating sections for nonlattice
points.
-/

import P.Periods.E.EvenThetaLevelProjectiveImmersion
import P.Periods.T.ThetaSectionExpansionAndVanishing

namespace PeriodLatticeRealization.ConcreteEstimates.VanishingSectionExists

open Transcendence.K Torsion5 Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem mem_periodLattice_iff4 {z : Fin g → ℂ} : z ∈ periodLattice3 Ω ↔ ∃ l, remaining_condition Ω (localShiftPoint l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      remaining_condition Ω (localShiftPoint (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [remaining_condition, localShiftPoint, hcLe2, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, hv⟩ => ⟨_, (e v).symm.trans hv⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem two_mul_pairing_int (b : LayeredIndex (Fin g) 2) {l : RatCharSpace (Fin g)} (hl : l ∈ intLattice (Fin g)) :
    ∃ z : ℤ, ((2 : ℕ) : ℚ) * hyPolar (hpq2 b) l = z := by
  obtain ⟨m, rfl⟩ := mem_intLattice_iff.1 hl
  refine ⟨∑ i, ((b.1 i : ℕ) : ℤ) * m.2 i - ∑ i, ((b.2 i : ℕ) : ℤ) * m.1 i, ?_⟩
  simp only [hyPolar, hpq2, ofIntPair2, dotProduct]
  push_cast
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring

theorem level_two_theta_section (hPos22 : CellAssignment Ω) (b : LayeredIndex (Fin g) 2) :
    IsLatticeSection Ω (intLattice (Fin g)) (2 ^ 2) (scaledTranslatedTheta Ω 2 (hpq2 b)) := by
  have := holomorphic_of_scaled_argument (hPos22.holomorphic.translateWitt hPos22 (withTensor (hpq2 b))) ((2 : ℕ) : ℝ)
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := two_mul_pairing_int b hl
  rw [translate_theta_of_even_scale hPos22 even_two hl, hz, PiIExponential.ex_eq_of_sub_even (t := 0) z (by simp)]
  simp [ex]

theorem exists_bounded_witnesses (hPos22 : CellAssignment Ω) {y : V (Fin g)} (hy : ∀ l, y ≠ localShiftPoint l) : ∃ F₁ F₂ : V (Fin g) → ℂ,
    IsLatticeSection Ω (intLattice (Fin g)) (2 ^ 2) F₁ ∧ IsLatticeSection Ω (intLattice (Fin g)) (2 ^ 2) F₂ ∧ F₁ 0 = 0 ∧ F₁ y ≠ 0 ∧
      F₂ 0 ≠ 0 := by
  classical
  have hSwap : ∀ a b, scaledTranslatedTheta Ω 2 (hpq2 b) a = scaledTranslatedThetaChar 2 Ω a b := fun a b => by rw [scaledTranslatedTheta, withTensor_ratTorsionRep]; rfl
  have E := theta_level_projective_immersion hPos22 even_two two_ne_zero
  obtain ⟨P, hP⟩ := hPos22.exists_differential_equiv_rat
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, scaledTranslatedThetaChar 2 Ω 0 b₀ ≠ 0 := Function.ne_iff.1 (by
    rw [hPos22.shifted_eq_exp_smul]
    exact smul_ne_zero (PiIExponential.ex_ne_zero _) (E.ne_zero _))
  obtain ⟨b, hb⟩ : ∃ b, scaledTranslatedThetaChar 2 Ω 0 b₀ * scaledTranslatedThetaChar 2 Ω y b - scaledTranslatedThetaChar 2 Ω 0 b * scaledTranslatedThetaChar 2 Ω y b₀ ≠ 0 := by
    by_contra! h
    have lin : scaledTranslatedThetaChar 2 Ω y = (scaledTranslatedThetaChar 2 Ω y b₀ / scaledTranslatedThetaChar 2 Ω 0 b₀) • scaledTranslatedThetaChar 2 Ω 0 := funext fun b' => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hb₀]
      linear_combination h b'
    rw [hPos22.shifted_eq_exp_smul, hPos22.shifted_eq_exp_smul, smul_smul, ← eq_inv_smul_iff₀ (PiIExponential.ex_ne_zero _), smul_smul] at lin
    have mem := (E.fibre _ _).1 ⟨_, lin⟩
    rw [show remaining_condition Ω 0 = 0 by rw [← hP, map_zero], sub_zero] at mem
    obtain ⟨l, hl⟩ := mem_periodLattice_iff4.1 mem
    rw [← hP] at hl
    exact hy l (P.injective hl).symm
  have m : ∀ b, scaledTranslatedTheta Ω 2 (hpq2 b) ∈ latticeSectionSpace Ω (intLattice (Fin g)) (2 ^ 2) := level_two_theta_section hPos22
  refine ⟨scaledTranslatedThetaChar 2 Ω 0 b₀ • scaledTranslatedTheta Ω 2 (hpq2 b) - scaledTranslatedThetaChar 2 Ω 0 b • scaledTranslatedTheta Ω 2 (hpq2 b₀), scaledTranslatedTheta Ω 2 (hpq2 b₀),
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (m b)) (Submodule.smul_mem _ _ (m b₀)), m b₀, ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hSwap]
    ring
  · simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hSwap] using hb
  · rwa [hSwap]

end PeriodLatticeRealization.ConcreteEstimates.VanishingSectionExists

import PCurvature.Monodromy.ExponentialApproximation
import PCurvature.ZeroEstimate.Defs
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Data.Sym.Card

namespace PCurvatureTheory.Monodromy
open MvPolynomial Module Filter PCurvatureTheory.Zero
open Fintype (card)
variable {τ R : Type} [Fintype τ] [NormedCommRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R]

theorem card_mon_le {m d : ℕ} (h : m ≤ d) : ∀ k, card (Zero.Mon (Fin m) k) ≤ (k + d - 1).choose d
  | 0 => by rw [Fintype.card_eq_zero_iff.2 ⟨fun α => Nat.not_lt_zero _ α.2⟩]; simp
  | k + 1 => by
    refine (Fintype.card_le_of_injective (fun α => (Sym.equivNatSumOfFintype (Fin (m + 1)) k).symm
      ⟨Fin.cons (k - α.1.degree) α.1, by have := α.2; simp [← Finsupp.degree_eq_sum]; omega⟩) fun α β e => ?_).trans ?_
    · exact Subtype.ext (by simp at e; exact e.2)
    rw [Sym.card_sym_eq_choose, Nat.choose_symm_of_eq_add (show k + 1 + d - 1 = d + k by omega)]
    exact Nat.choose_le_choose _ (by simp; omega)

theorem exists_pullback (π : MvPolynomial τ ℂ →ₐ[ℂ] R) (surj : Function.Surjective π) (k : ℕ) :
    ∃ K : ℝ, ∀ I : Submodule ℂ R, (∀ f ∈ idealOfVars τ ℂ ^ k, π f ∈ I) → ∃ J : Submodule ℂ (Zero.Mon τ k → ℂ),
      finrank ℂ J + finrank ℂ R = card (Zero.Mon τ k) + finrank ℂ I ∧ ∀ f η, (∀ o : R, ‖o‖ ≤ 1 → Close I η (o * π f)) →
      ∀ γ : Zero.Mon τ k, ∃ z ∈ J, ∀ α : Zero.Mon τ k, ‖(monomial γ.1 1 * f).coeff α.1 - z α‖ ≤ K * η := by
  obtain ⟨ψ, hψ⟩ := π.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 surj)
  replace hψ x : π (ψ x) = x := congr($hψ x)
  let c : MvPolynomial τ ℂ →ₗ[ℂ] Zero.Mon τ k → ℂ := .pi fun α => lcoeff ℂ α.1
  let s := Fintype.linearCombination ℂ fun α : Zero.Mon τ k => monomial α.1 (1 : ℂ)
  obtain ⟨K, pos, hK⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun γ : Zero.Mon τ k => eventually_ge_atTop ‖π (monomial γ.1 1)‖)).exists
  refine ⟨‖(c ∘ₗ ψ).toContinuousLinearMap‖ * K, fun I hI => ?_⟩
  let g := I.mkQ ∘ₗ π.toLinearMap ∘ₗ s
  have hg f : g (c f) = I.mkQ (π f) := (Submodule.Quotient.eq I).2 <| by
    classical
    refine map_sub π .. ▸ hI (s (c f) - f) ((mem_pow_idealOfVars_iff' ..).2 fun α hα => ?_)
    lift α to Zero.Mon τ k using hα
    simp [s, c, Fintype.linearCombination_apply, coeff_monomial, Subtype.coe_inj]
  refine ⟨g.ker, ?_, fun f η h γ => ?_⟩
  · have := g.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 ((I.mkQ_surjective.comp surj).forall.2 fun f => ⟨_, hg f⟩), finrank_top, finrank_pi] at this
    have := I.finrank_quotient_add_finrank; omega
  obtain ⟨i, hi, le⟩ := (h ((K : ℂ)⁻¹ • π (monomial γ.1 1)) (by simpa [norm_smul, abs_of_pos pos, inv_mul_le_one₀ pos] using hK γ)).smul' K
  rw [smul_mul_assoc, smul_inv_smul₀ (mod_cast pos.ne'), ← map_mul, Complex.norm_of_nonneg pos.le] at le
  refine ⟨c (monomial γ.1 1 * f - ψ (π (monomial γ.1 1 * f) - i)), by rw [LinearMap.mem_ker, hg]; simpa [hψ] using hi, fun α => ?_⟩
  rw [mul_assoc]
  exact le_of_eq_of_le (by simp [c]) ((norm_le_pi_norm _ α).trans ((c ∘ₗ ψ).toContinuousLinearMap.le_opNorm_of_le le))

end PCurvatureTheory.Monodromy

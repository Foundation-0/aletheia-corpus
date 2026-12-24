/- Reading edition
Assembles computability closure, integer relation bounds, height transfer and arithmetic
input into a primitive recursive bound on parameter heights in terms of the degree, log N
and the discriminant.
-/

import P.Hypersurfaces.H.HeightEstimatesFromJacobianRelations
import P.Hypersurfaces.F.FinalHeightBoundAssembly
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module
namespace SmoothHypersurfaces2.Vojta
open FinalHeightAssembly

theorem primrec_parameter_height_bound : ArithmeticComputability2 → WordPolynomialBounds → ImplicitDerivativeHeightBound → DiagonalJacobianHeightBound → ArithmeticCore.PointBounds2.ExplicitTangentAndRadicalBounds → JacobianParameterHeightBound := by
  intro cp wd hAux fl hFiniteType
  have ad : ∀ f g : ℕ → ℕ, Primrec f → Primrec g → Primrec fun σ => f σ ^ g σ := fun f g a b => ((cp f g).1 a b).2.2.1
  have hPrimrecMono : ∀ k : ℕ, (Primrec fun g : ℕ => StatementData.expTower 3 (k * (g + 1) ^ 5)) ∧ Monotone fun g : ℕ => StatementData.expTower 3 (k * (g + 1) ^ 5) := primrec_and_monotone_triple_exp ad
  obtain ⟨T, ⟨hTPrimrec, hTMono⟩, hTBound⟩ : ∃ T, (Primrec T ∧ Monotone T) ∧ ArithmeticCore.PointBounds2.TangentMinorHeightBound T := ⟨_, hPrimrecMono _, hFiniteType⟩
  obtain ⟨pE, C, auxOffset, hC⟩ := constantLift ad hTPrimrec hTMono
  refine ⟨_, pE, C, auxOffset, fun σ b p N ι K _ _ _ y τ hbLe pb hNPos ⟨c, hcBound, m, hmBound, u, v, ξ, f, fr, hfNeZero, _, hTauNeZero, hj, c1, c2⟩ int i => (FinalHeightAssembly.one2 τ i).trans ?_⟩
  choose R hR using fun k : Fin c × Fin p => ((hj k.1).2.2.2 k.2).2
  obtain ⟨t1, t2, hT3⟩ := jacobian_det_ne_zero_of_relations (u := fun k : Fin c × Fin p => u k.1 k.2) (v := fun a k => v k.1 a k.2) (fun k => (hR k).2) fun _ => rfl
  obtain ⟨a, a', h⟩ := fl b c m p N ι K y τ u (fun j => base_scale_input (u j) (v j)) ξ f hcBound hmBound hNPos hfNeZero (fun a => (hTauNeZero a).1) (fun j => ⟨(hj j).1, (hj j).2.1, fun l e => (hj j).2.1
    (Matrix.det_eq_zero_of_column_eq_zero l fun s => (congrArg (v j s l / ·) e).trans (div_zero _))⟩) c1 c2 int
  rcases hTBound (2 * (b + 1) ^ 5) (Fin p) (Fin c × Fin p) _ (le_trans (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      nlinarith [Nat.mul_le_mul hcBound pb]) (small b))
    (fun k => degree_and_coeff_sum_rename_le (inj k) (by rw [Fintype.card_option, Fintype.card_fin]; omega) (small b) ((wd _ _ b).2.2 (hR k).1).2.1 ((wd _ _ b).2.2 (hR k).1).2.2) K _
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun k : Fin c × Fin p => v k.1 s k.2) ⟨t1, t2, fun _ _ => rfl, hT3⟩ with ⟨H, H0, hBounds30, e⟩ | k
  · exact absurd (fr H ((wd _ H _).1 (hBounds30.1.trans Nat.lt_two_pow_self.le) (nat_abs_coeff_le_of_sum_le hBounds30.2)) e) H0
  have h0 := (Height.zero_le_logHeight₁ _).trans (FinalHeightAssembly.one2 τ i)
  exact le_two_mul_pow_mul_of_coupled_bounds hmBound (Nat.one_le_cast.2 finrank_pos) h0 (Real.log_natCast_nonneg N) (routedValue K) (hC σ b hbLe) h
    ((k (fun w t => .inr (a w, t)) (fun w t => .inr (a' w, t)) (fun w => (hj _).2.1) fun w => (hj _).2.1).trans (add_le_add le_rfl (dyadicThreshold _ K)))
    (FinalHeightAssembly.sum2 hcBound pb h0 (Nat.cast_nonneg _) (FinalHeightAssembly.one2 τ) fun l => hAux b _ K τ _ _ ((hj l.1).2.2.2 l.2).2)

end SmoothHypersurfaces2.Vojta

/- Reading edition
Shows bounded algebraic numbers behave well under roots and dot products, and that a
homogeneous vanishing polynomial can be replaced by one whose partial derivatives evaluate
to bounded algebraic numbers.
-/

import P.PureShimura.C.CramerKernelSpanAndIntegralBounds
import P.PureShimura.A.AffineSubstitutionAndCauchyEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.RationalPeriodMap
open Matrix PureShimura2.W.CramerKernelSpan
open W (IsBoundedAlgebraic)
variable {V : ℝ}

section
open MvPolynomial
theorem exists_root_of_pow_eq {x : ℂ} {m : ℕ} (m0 : 0 < m) (hVNonneg2 : 0 ≤ V) (h : IsBoundedAlgebraic V (x ^ m)) : IsBoundedAlgebraic V x := ⟨IsIntegral.of_pow m0 h.1, fun σ => by
  rcases le_total ‖σ x‖ 1 with l | l
  · exact l.trans (Real.one_le_exp hVNonneg2)
  · exact (le_self_pow₀ l m0.ne').trans ((norm_pow _ _).symm.trans_le ((congrArg norm (map_pow σ x m)).symm.trans_le (h.2 σ)))⟩
theorem isBoundedAlgebraic_dotProduct {r : ℕ} {a u : Fin r → ℂ} {B B' : ℝ} (h : ∀ i, IsBoundedAlgebraic B (a i)) (h' : ∀ i, IsBoundedAlgebraic B' (u i)) : IsBoundedAlgebraic (r + (B + B')) (a ⬝ᵥ u) := by
  have := ratio_scalar_descends (B' := r) Finset.univ (fun _ => 1) _ (fun i _ => mul (h i) (h' i)) (by
    simpa using (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp r))
  simpa only [Int.cast_one, one_mul, dotProduct] using this
def b1 (s : ℕ) (V : ℝ) : ℝ := (V + 1) ^ s * V + ((V + 1) ^ s * (V * V + (V + 1) ^ s) + V * V)
theorem exists_bounded_derivative_relation {A σ : Type} [Fintype σ] [DecidableEq σ] {S : Set A} {x : A → σ → ℂ} (h : ∀ y ∈ S, ∀ o, IsBoundedAlgebraic V (x y o)) {F : MvPolynomial σ ℂ}
    {δ s : ℕ} (hFirstFamily : F ≠ 0) (hF : F.IsHomogeneous δ) (z : ∀ y ∈ S, eval (x y) F = 0) (hDegLe43 : δ ≤ V) (cs : Fintype.card σ ≤ s) :
    ∃ G : MvPolynomial σ ℂ, G ≠ 0 ∧ G.IsHomogeneous δ ∧ ∀ y ∈ S, eval (x y) G = 0 ∧ ∀ o, IsBoundedAlgebraic (b1 s V) (eval (x y) (pderiv o G)) := by
  have hVNonneg2 : 0 ≤ V := δ.cast_nonneg.trans hDegLe43
  have dg : ∀ μ : F.support, ∑ o, μ.1 o = δ := fun μ => by
    rw [← hF (mem_support_iff.1 μ.2), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  have le : ∀ (μ : F.support) o, μ.1 o ≤ δ := fun μ o => dg μ ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  have mon : ∀ y ∈ S, ∀ (μ : F.support) (ν : σ →₀ ℕ), ν ≤ μ.1 → IsBoundedAlgebraic (V * V) (ν.prod fun o k => x y o ^ k) := fun y m μ ν l => by
    rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    refine mono (abelianProd _ _ _ fun o _ => pow (h y m o) (ν o)) ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 ((Finset.sum_le_sum fun o _ => l o).trans_eq (dg μ))).trans hDegLe43) hVNonneg2
  have cd : (Fintype.card F.support : ℝ) ≤ (V + 1) ^ s := by
    have := Fintype.card_le_of_injective (fun (μ : F.support) o => (⟨μ.1 o, Nat.lt_succ_of_le (le μ o)⟩ : Fin (δ + 1)))
      fun μ ν e => Subtype.ext (Finsupp.ext fun o => congrArg Fin.val (congrFun e o))
    rw [Fintype.card_fun, Fintype.card_fin] at this
    refine (Nat.cast_le.2 (this.trans (Nat.pow_le_pow_right δ.succ_pos cs))).trans ?_
    push_cast
    gcongr
  have ev : ∀ (c : F.support → ℂ) y, eval (x y) (∑ μ : F.support, monomial μ.1 (c μ)) =
      (fun μ : F.support => μ.1.prod fun o k => x y o ^ k) ⬝ᵥ c := fun c y => by
    simp only [map_sum, eval_monomial, dotProduct, mul_comm]
  obtain ⟨μ₀, m0⟩ := support_nonempty.2 hFirstFamily
  obtain ⟨c, ⟨c1, c2⟩, hC⟩ := representativeOrZero (hSizeBound18 S F.support (fun y μ => μ.1.prod fun o k => x y o ^ k) (V * V) (Fintype.card F.support)
    (by positivity) (fun y μ => mon y y.2 μ _ le_rfl) ((Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℂ))
      (fun μ => F.coeff μ) fun y => (ev _ y).symm.trans (by
        rw [Finset.sum_coe_sort F.support fun μ => monomial μ (F.coeff μ), ← as_sum]; exact z y y.2)) (j := ⟨μ₀, m0⟩) (mem_support_iff.1 m0)
  refine ⟨∑ μ : F.support, monomial μ.1 (c μ), fun e => hC ?_, .sum _ _ _ fun μ _ => isHomogeneous_monomial _
    (hF.degree_eq_sum_deg_support μ.2).symm, fun y m => ⟨(ev c y).trans (c1 ⟨y, m⟩), fun o => ?_⟩⟩
  · have := congrArg (fun P : MvPolynomial σ ℂ => P.coeff μ₀) e
    beta_reduce at this
    rw [coeff_sum, Finset.sum_eq_single ⟨μ₀, m0⟩ (fun μ _ n => by rw [coeff_monomial, if_neg fun k => n (Subtype.ext k)])
      (fun h => absurd (Finset.mem_univ _) h), coeff_monomial, if_pos rfl] at this
    simpa using this
  have := ratio_scalar_descends (B' := (V + 1) ^ s * V) Finset.univ (fun μ : F.support => (μ.1 o : ℤ)) _ (fun μ _ => mul (mono (c2 μ)
    (B' := (V + 1) ^ s * (V * V + (V + 1) ^ s)) (by gcongr)) (mon y m μ (μ.1 - Finsupp.single o 1) tsub_le_self)) (by
      refine (Finset.sum_le_card_nsmul _ _ V fun μ _ => ?_).trans (((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right cd hVNonneg2)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
      rw [Int.cast_natCast, Nat.abs_cast]
      exact (Nat.cast_le.2 (le μ o)).trans hDegLe43)
  simp only [map_sum, pderiv_monomial, eval_monomial]
  simpa only [b1, Int.cast_natCast, mul_left_comm, mul_assoc] using this
def traceOrthogonalCenter (n Δ : ℕ) : ℕ := (n + 1) * ((Δ + 1) ^ (1 + n ^ 2 + n) * (n + 1) ^ n * 1)
def cubicTagBound (n : ℕ) (V : ℝ) : ℝ := V * (V * (V * b1 (n + 2) V + V)) + (V * V + 1) * V
end
open Polynomial in
theorem exists_pow_bound_with_upper_bound (n c₁ : ℕ) : ∃ c : ℕ, ∀ (Δ : ℕ) (B : ℝ), 0 ≤ B → ∃ V : ℝ, traceOrthogonalCenter n Δ ≤ V ∧ B ≤ V ∧
    V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n + ((V + V * (V * V + 1) + V ^ (n + 1) + cubicTagBound n V + 2) ^ c₁ + V) +
      (V * (V * V + 1) + (V * (V * V + 1) + V * (V * (V * (V * V))))) ≤ (Δ + B + 2) ^ c := by
  obtain ⟨a, ha⟩ := GeometricPointStabilizers.bigN.exists_pow_bound_polynomial (C (n + 1 : ℝ) * (X ^ (1 + n ^ 2 + n) * C (n + 1 : ℝ) ^ n * 1) + X)
  obtain ⟨b, hb⟩ := GeometricPointStabilizers.bigN.exists_pow_bound_polynomial (X * X ^ n ^ 2 * (X * (X * X + 1) + 1) ^ n + ((X + X * (X * X + 1) + X ^ (n + 1) + (X * (X * (X *
    ((X + 1) ^ (n + 2) * X + ((X + 1) ^ (n + 2) * (X * X + (X + 1) ^ (n + 2)) + X * X)) + X)) + (X * X + 1) * X) + 2) ^ c₁ + X) +
      (X * (X * X + 1) + (X * (X * X + 1) + X * (X * (X * (X * X))))))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one] at ha hb
  refine ⟨a * b, fun Δ B hDelta => ?_⟩
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h1 := ha (Δ + B + 2) (by linarith)
  have h2 : (traceOrthogonalCenter n Δ : ℝ) ≤ (n + 1) * ((Δ + B + 2) ^ (1 + n ^ 2 + n) * (n + 1) ^ n * 1) := by
    have : (Δ : ℝ) + 1 ≤ Δ + B + 2 := by linarith
    rw [traceOrthogonalCenter]; push_cast; gcongr
  have h3 : (0 : ℝ) ≤ traceOrthogonalCenter n Δ := Nat.cast_nonneg _
  exact ⟨(Δ + B + 2) ^ a, by linarith, by linarith, (hb _ (by linarith)).trans_eq (pow_mul _ _ _).symm⟩

end PureShimura2.ModelValuationsAndHeights.RationalPeriodMap

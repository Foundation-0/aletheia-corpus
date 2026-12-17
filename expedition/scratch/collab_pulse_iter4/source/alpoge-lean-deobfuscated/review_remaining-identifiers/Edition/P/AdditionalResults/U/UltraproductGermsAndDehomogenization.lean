/- Reading edition
Relates germs along an ultrafilter to places and ring maps, and dehomogenizes binary forms
into univariate polynomials, tracking evaluation, derivatives, nonvanishing and
homogeneity of Jacobians.
-/

import P.AdditionalResults.V.ValuativeCountingOfDoubleRoots
import P.AdditionalResults.D.DerivationsAndJacobianValuationBounds
import P.AdditionalResults.U.UltraproductCurveChainReduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.IntersectionCountBound
open MvPolynomial Filter BoundContext ArithmeticBackground SupplementaryConditions.TraceForms
noncomputable section

theorem eventually_exists_place_extending {K F : Type} [Field K] [Field F] (f : K →+* F) (G : Finset (Germ hyperfilterNat K)) :
    ∀ᶠ n in hyperfilterNat, ∃ z : ArithmeticCore.V.RationalPoint2 (Germ hyperfilterNat K) F, ∀ g ∈ G, g ∈ z.A ∧ z.val g = f (germRep g n) := by
  let ψ : MvPolynomial G ℤ →+* ℕ → K := eval₂Hom (Int.castRingHom _) fun g => germRep g.1
  have x : ∀ g : G, ψ (X g) = germRep g.1 := fun g => eval₂Hom_X' _ _ g
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian _ : (RingHom.ker ((germRingHom4 K).comp ψ)).FG)
  filter_upwards [(eventually_all_finset s).2 fun P hP => Germ.coe_eq.1 (show (ψ P : Germ hyperfilterNat K) = ((0 : ℕ → K) : Germ hyperfilterNat K)
    from RingHom.mem_ker.1 (hs ▸ Submodule.subset_span hP : P ∈ RingHom.ker ((germRingHom4 K).comp ψ)))] with n h
  have le : RingHom.ker ((germRingHom4 K).comp ψ) ≤ RingHom.ker (f.comp ((Pi.evalRingHom _ n).comp ψ)) :=
    hs ▸ Submodule.span_le.2 fun P hP => (congrArg f (h P hP)).trans f.map_zero
  obtain ⟨z, hz⟩ := AffineLogJacobian.exists_point_of_bounded _ _ fun P h => le h
  refine ⟨z, fun g hg => ?_⟩
  obtain ⟨h1, h2⟩ := hz g (X ⟨g, hg⟩) 1 (by rw [map_one]; exact one_ne_zero) (by
    rw [map_one, mul_one]; exact ((congrArg (germRingHom4 K) (x ⟨g, hg⟩)).trans (out_coe_eq g)).symm)
  exact ⟨h1, h2.trans (by rw [map_one, div_one]; exact congrArg (fun p : ℕ → K => f (p n)) (x ⟨g, hg⟩))⟩

theorem exists_germ_ringHom {K L : Type} [Field K] [Field L] (f : K →+* L) :
    ∃ φ : Germ hyperfilterNat K →+* Germ hyperfilterNat L, ∀ a, ∀ᶠ n in hyperfilterNat, germRep (φ a) n = f (germRep a n) :=
  ⟨{ toFun := Germ.map f
     map_one' := congrArg (germRingHom4 L) (_root_.funext fun _ => f.map_one)
     map_zero' := congrArg (germRingHom4 L) (_root_.funext fun _ => f.map_zero)
     map_mul' := fun a b => Germ.inductionOn₂ a b fun _ _ => congrArg (germRingHom4 L) (_root_.funext fun _ => f.map_mul _ _)
     map_add' := fun a b => Germ.inductionOn₂ a b fun _ _ => congrArg (germRingHom4 L) (_root_.funext fun _ => f.map_add _ _) },
    fun a => eventually_out_of_eq (f := fun n => f (germRep a n)) (congrArg (Germ.map f) (out_coe_eq a).symm)⟩

def dehomogenizeBinary2 : ArithmeticCompatibleForms Qbar 1 →ₐ[Qbar] Polynomial Qbar := aeval ![1, Polynomial.X]

theorem dehomogenize_eval2 (G : ArithmeticCompatibleForms Qbar 1) (P : Qbar) : (dehomogenizeBinary2 G).eval P = eval ![1, P] G :=
  (eval_aeval_polynomial _ P G).trans (congrArg (aeval · G) (_root_.funext fun i => by fin_cases i <;> simp))

theorem dehomogenize_derivative3 (G : ArithmeticCompatibleForms Qbar 1) : (dehomogenizeBinary2 G).derivative = dehomogenizeBinary2 (pderiv 1 G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [dehomogenizeBinary2]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    fin_cases i <;> simp [dehomogenizeBinary2] <;> ring

theorem chart2 {t : Fin 2 → Qbar} (h : t 0 ≠ 0) : t = t 0 • ![1, t 1 / t 0] := by
  funext i
  fin_cases i
  · simp
  · simp [mul_div_cancel₀ _ h]

theorem eval_eq_pow_mul_dehomogenize2 {G : ArithmeticCompatibleForms Qbar 1} {e : ℕ} (h : G.IsHomogeneous e) {t : Fin 2 → Qbar} (h0 : t 0 ≠ 0) :
    eval t G = t 0 ^ e * (dehomogenizeBinary2 G).eval (t 1 / t 0) := by rw [dehomogenize_eval2, ← eval_smul_of_isHomogeneous2 h, ← chart2 h0]

theorem dehomogenize_ne_zero5 {G : ArithmeticCompatibleForms Qbar 1} {e : ℕ} (h : G.IsHomogeneous e) (h0 : G ≠ 0) : dehomogenizeBinary2 G ≠ 0 := fun c =>
  mul_ne_zero (X_ne_zero 0) h0 (MvPolynomial.funext fun t => by
    rw [map_mul, eval_X, map_zero]
    by_cases z : t 0 = 0
    · rw [z, zero_mul]
    · rw [eval_eq_pow_mul_dehomogenize2 h z, c, Polynomial.eval_zero, mul_zero, mul_zero])

theorem jacobian_isHomogeneous {k : Type} [Field k] {f : Fin 2 → ArithmeticCompatibleForms k 2} (h : ∀ i, CoordDual (f i)) :
    (jacobianDeterminant f).IsHomogeneous ((f 0).totalDegree - 1 + ((f 1).totalDegree - 1)) :=
  ((h 0).2.pderiv.mul (h 1).2.pderiv).sub (add_comm ((f 1).totalDegree - 1) _ ▸ (h 1).2.pderiv.mul (h 0).2.pderiv)

def Core (m : ℕ → ℕ) (ι : ℕ → Fin 3 → ArithmeticCompatibleForms Qbar 1) : Prop :=
  ∀ (B : Type) [Fintype B] (f : B → Fin 2 → ArithmeticCompatibleForms Q 2), (∀ β i, CoordDual (f β i)) →
    ∀ᶠ n in hyperfilterNat, ∃ S : Finset Qbar, S.card ≤ 7 * m n ∧ ∀ P, ((dehomogenizeBinary2 (ι n 0)).eval P ≠ 0 → ∃ β,
      eval (fun i => (dehomogenizeBinary2 (ι n i)).eval P) (composeLeft n (jacobianDeterminant (f β))) ≠ 0 ∧
        (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (fun i => dehomogenizeBinary2 (ι n i)) (composeLeft n (f β 0 * f β 1))) → P ∈ S

variable (ratio_mem_adjoin : CurveParamFacts) {m : ℕ → ℕ} {ι : ℕ → Fin 3 → ArithmeticCompatibleForms Qbar 1} {q : ℕ → ArithmeticCompatibleForms Qbar 2}
  (hp : ∀ n, pairConsistencyIndicator (m n) (ι n) (q n)) (hm : Tendsto m hyperfilterNat atTop)
include ratio_mem_adjoin hp hm

theorem nz {F : ArithmeticCompatibleForms Q 2} (h : CoordDual F) : ∀ᶠ n in hyperfilterNat, aeval (fun i => dehomogenizeBinary2 (ι n i)) (composeLeft n F) ≠ 0 := by
  filter_upwards [eventually_slice_coord h, eventually_slice_totalDegree F, hm.eventually_gt_atTop F.totalDegree] with n h1 h2 h3
  rw [← comp_aeval]
  refine dehomogenize_ne_zero5 (h1.2.aeval _ (hp n).hom.1) fun e => h3.not_ge ?_
  rw [← h2, ← (hp n).hom.2.totalDegree (hp n).prime.ne_zero]
  exact totalDegree_le_of_dvd_of_isDomain (((ratio_mem_adjoin Qbar _ _ _ (hp n)).1 _ h1).1 e) h1.1

end
end SupplementaryConditions.IntersectionCountBound

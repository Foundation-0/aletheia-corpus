/- Reading edition
Proves that for each admissible subvariety one can choose dimension-plus-one theta
coordinates on which no nonzero homogeneous polynomial vanishes identically along the
subvariety.
-/

import P.AdditionalResults.U.UnlikelyIntersectionStatements
import P.AdditionalResults.N.NoetherNormalizationDegreeBounds

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.U
open Siegel2 MvPolynomial

theorem exists_independent_coordinate_choice (k1_2 : F.AdjointPairs) (k2 : F.OperatorAnticommutators) (tensor2 : F.ModelDimensionFormula) (hFinMod : DefiningMatrixHeightBound) {g M : ℕ} {V : Set (CoordinateFamily g)} (lv : logT g M) (hV : Sub M V) :
    ∃ J : Fin (complexDimension2 M V + 1) → LayeredIndex g M, ∀ (k : ℕ) (Q : MvPolynomial (Fin (complexDimension2 M V + 1)) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ V, eval (thetaConstantAtLevel M τ ∘ J) Q = 0) → Q = 0 := by
  classical
  have hLevelAux := hFinMod g M _ lv.1
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  have sub : V ⊆ siegelProof g := by obtain ⟨T, -, e⟩ := hV.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hLevelAux.ne τ₀ (sub h₀))
  obtain ⟨pr, -, -⟩ := ((k2 _ _ _ _ _ hLevelAux).2 c₀).1 V hV ⟨τ₀, h₀, hc⟩
  have hVEq : complexDimension2 M V = _ := (tensor2 _ _ _ _ _ hLevelAux).2 V c₀ hV ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, -⟩ := k1_2 _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 hVEq.le
  have mem : ∀ P, (∀ τ ∈ V, thetaConstantAtLevel M τ c₀ ≠ 0 → aeval (F.embed2 (thetaConstantAtLevel M) c₀ τ) P = 0) → P ∈ F.hSegment (thetaConstantAtLevel M) c₀ V :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  clear hVEq a1
  generalize complexDimension2 M V = w at j hj
  refine ⟨Fin.cons c₀ j, fun k Q hQ h => by_contra fun h0 => ?_⟩
  have key : ∀ z : Fin w → ℂ, aeval z (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) ℂ) Q) =
      aeval (Fin.cons 1 z : Fin (w + 1) → ℂ) Q := fun z => by
    rw [comp_aeval_apply]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have hEvalQ := hj (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) ℂ) Q) (mem _ fun τ a b => by
    have e := X.aeval_smul_homogeneous4 hQ (thetaConstantAtLevel M τ c₀)⁻¹ (thetaConstantAtLevel M τ ∘ (Fin.cons c₀ j : Fin (w + 1) → LayeredIndex g M))
    rw [show aeval (thetaConstantAtLevel M τ ∘ _) Q = 0 from h τ a, mul_zero] at e
    rw [aeval_rename, key, ← e]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [b]
    · simpa [F.embed2] using div_eq_inv_mul _ _)
  obtain ⟨x, x0, hx⟩ := X.exists_eval_ne_zero_normalized hQ h0 0
  have e := key (Fin.tail x)
  rw [hEvalQ, map_zero, ← x0, Fin.cons_self_tail] at e
  exact hx e.symm

theorem exists_algebraically_independent_coordinates (fx : IsTrivialOn) {g M : ℕ} {V : Set (CoordinateFamily g)} (lv : logT g M) (hV : Sub M V) :
    ∃ J : Fin (complexDimension2 M V + 1) → LayeredIndex g M, ∀ (k : ℕ) (Q : MvPolynomial (Fin (complexDimension2 M V + 1)) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ V, eval (thetaConstantAtLevel M τ ∘ J) Q = 0) → Q = 0 :=
  exists_independent_coordinate_choice fx.hAdjointPairs fx.hAnticommutators fx.hFieldInput fx.bounded8 lv hV

end GrowthBounds.U

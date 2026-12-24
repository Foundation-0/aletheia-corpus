/- Reading edition
Shows that a subvariety with bounded theta relations in its dimension is cut out by theta
equations whose degree is bounded by an explicit Ackermann-type function of the parameter.
-/

import P.AdditionalResults.U.UnlikelyIntersectionStatements
import P.AdditionalResults.N.NoetherNormalizationDegreeBounds

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.U.EquationHeightBound
open Siegel2 MvPolynomial

theorem cut_out_of_bounded_relations (k1_2 : F.AdjointPairs) (k2 : F.OperatorAnticommutators) (tensor2 : F.ModelDimensionFormula) (hFinMod : DefiningMatrixHeightBound) {g M ω R : ℕ} {𝒯} {W : Set (CoordinateFamily g)} (lv : GradingRep g M 𝒯)
    (hR : ScaleAtLeast65536 R) (hM : M ^ (2 * g) ≤ R) (hω : ω ≤ R) (hW : Sub M W) (hd : HasBoundedThetaRelations Set.univ M (complexDimension2 M W) ω W) :
    IsCutOutByThetaEquations Set.univ M (slotDegree 11 R) W := by
  classical
  have hLevelSpec := hFinMod g M _ lv
  obtain ⟨τ₀, h₀⟩ := hW.2.1
  have sub : W ⊆ siegelProof g := by obtain ⟨T, -, e⟩ := hW.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hLevelSpec.ne τ₀ (sub h₀))
  obtain ⟨pr, hz, -⟩ := ((k2 _ _ _ _ _ hLevelSpec).2 c₀).1 W hW ⟨τ₀, h₀, hc⟩
  have hWEq : complexDimension2 M W = _ := (tensor2 _ _ _ _ _ hLevelSpec).2 W c₀ hW ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, a2, -⟩ := k1_2 _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 hWEq.le
  rw [← hWEq] at a2
  have N : Fintype.card (LayeredIndex g M) ≤ R := by simpa [two_mul] using hM
  have mem : ∀ P, (∀ τ ∈ W, thetaConstantAtLevel M τ c₀ ≠ 0 → aeval (F.embed2 (thetaConstantAtLevel M) c₀ τ) P = 0) → P ∈ F.hSegment (thetaConstantAtLevel M) c₀ W :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  generalize F.hSegment (thetaConstantAtLevel M) c₀ W = 𝔭 at pr hz hj mem
  generalize complexDimension2 M W = w at j hj a2 hd
  have ev : ∀ P, aeval (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) P = 0 ↔ P ∈ 𝔭 := fun P => by
    rw [← comp_aeval_apply, aeval_X_left_apply]; exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨{P | CoordDual Set.univ (slotDegree 11 R) P ∧ P ∈ 𝔭}, fun P h => h.1, Set.Subset.antisymm (fun τ h => ?_) fun τ h => ?_⟩
  · refine ⟨sub h, ?_⟩
    rintro P ⟨⟨⟨n, -, p1⟩, -⟩, p2⟩
    exact (hz.ge h).2 P p2 n p1
  refine hz.le ⟨h.1, fun f hF d hf => by_contra fun hNotConclusion => ?_⟩
  let e : Fin (w + 2) ≃ Option (Option (Fin w)) := (finSuccEquiv _).trans (finSuccEquiv w).optionCongr
  obtain ⟨n, n1, f', hPolynomialSpec, hPolynomialConstraint, hPolynomialRelation⟩ := X.exists_bounded_separating_relation2 (k := ℂ) (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) (fun o => o.elim c₀ j)
    (Ideal.Quotient.eq.2 (mem _ fun τ _ a => by simp [F.embed2, a]))
    (fun P a => hj P ((ev _).1 (by rw [aeval_rename]; exact a))) (b := R) (lt_of_lt_of_le (by norm_num) hR)
    (fun a => by
      obtain ⟨n, P, p1, p2, ⟨⟨m, m1, hMSpec⟩, -⟩, hPRelation⟩ := hd fun i => (e i).elim a fun o => o.elim c₀ j
      refine ⟨m, m1.trans ((Nat.cast_le.1 p1).trans hω), rename e P,
        (map_ne_zero_iff _ (rename_injective _ e.injective)).2 p2, hMSpec.rename_isHomogeneous, ?_⟩
      have := (ev _).2 (mem (rename (fun i => (e i).elim a fun o => o.elim c₀ j) P) fun τ a1 _ => by
        have := X.aeval_smul_homogeneous4 hMSpec (thetaConstantAtLevel M τ c₀)⁻¹ (thetaConstantAtLevel M τ ∘ fun i => (e i).elim a fun o => o.elim c₀ j)
        rw [show aeval (thetaConstantAtLevel M τ ∘ _) P = 0 from hPRelation τ a1, mul_zero] at this
        rw [aeval_rename, ← this]; congr 2; ext i; exact div_eq_inv_mul _ _)
      rw [aeval_rename] at this ⊢
      exact this) (hLevelSpec.ne τ h.1) hf ((ev f).2 hF) hNotConclusion
  refine hPolynomialRelation (h.2 f' ⟨⟨⟨n, n1.trans ((?_ : Le 11 R _) hR), hPolynomialSpec⟩, fun _ => trivial⟩, (ev f').1 hPolynomialConstraint⟩)
  have hLeRefl : ∀ i, Le i R R := fun _ => .pairSub le_rfl
  have hLeCard : ∀ i, Le i R (Fintype.card (LayeredIndex g M)) := fun _ => .pairSub N
  have l1 : ∀ i, Le (i + 1) R (w + 1) := fun _ => .add (.pairSub (a2.trans N)) .discriminant_estimates_le_bound
  have hLeAddTwo : ∀ i, Le (i + 2) R (w + 1 + 1) := fun i => .add (l1 i) .discriminant_estimates_le_bound
  exact ((hLeAddTwo 8).mul (((hLeRefl 7).pow (hLeCard 7)).mul ((Le.add (((hLeAddTwo 2).mul ((hLeAddTwo 1).mul .discriminant_estimates_le_bound)).mul ((hLeCard 4).mul (hLeRefl 4))) .discriminant_estimates_le_bound).pow
    (l1 6))))

theorem equation_height_bound_of_inputs (k1_2 : F.AdjointPairs) (k2 : F.OperatorAnticommutators) (tensor2 : F.ModelDimensionFormula) (hFinMod : DefiningMatrixHeightBound) : EquationHeightBound := fun _ _ _ _ _ lv hR hM hω hW hd => by
  obtain ⟨𝒢, h1, h2⟩ := cut_out_of_bounded_relations k1_2 k2 tensor2 hFinMod lv.1 hR hM hω hW hd
  refine ⟨𝒢, fun P h => ?_, h2⟩
  obtain ⟨⟨n, a, b⟩, c⟩ := h1 P h
  exact ⟨⟨n, le_E_one_of_Le hR (Le.mono (j := 11) fun _ => a), b⟩, c⟩

end GrowthBounds.U.EquationHeightBound

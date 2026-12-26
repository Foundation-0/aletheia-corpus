/- Reading edition
Transfers bounded-size algebraicity along field embeddings, bounds a fourfold iterate of a
growth function at twice the argument by a lifted function, and assembles a growth bound
statement.
-/

module
public import P.Consequences.B.BoundedChartArithmetic
public import P.Consequences.B.BoundedConstantFieldSpecialisation
public import P.Consequences.D.DerivationScalarChange
public import P.Consequences.L.LocusDifferenceIsSubgroup
public import P.Vojta.A.ArithmeticAndEvaluationBoundProjections

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

namespace SubgroupDecompositionReduction

theorem algOfSize_algebraMap_sum_elim {C Ω α β : Type} [Field C] [Field Ω] [Algebra C Ω] {u : α → C} (w : β → Ω) {m : ℕ} {x : C}
    (h : AlgOfSize2 m u x) : AlgOfSize2 m (Sum.elim (fun i => algebraMap C Ω (u i)) w) (algebraMap C Ω x) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename (Option.map Sum.inl) H, fun h0 => hH (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h0, map_zero])), hb.rename _, ?_⟩
  rw [aeval_rename]
  have e : ((fun o : Option (α ⊕ β) => o.elim (algebraMap C Ω x) (Sum.elim (fun i => algebraMap C Ω (u i)) w)) ∘
      Option.map Sum.inl) = algebraMap C Ω ∘ fun o : Option α => o.elim x u := by
    funext o
    cases o <;> rfl
  rw [e, aeval_algebraMap_apply, hz, map_zero]

theorem iterate_four_double_le {G G' : ℕ → ℕ} (h : IteratedLift 1 G G') (g : ℕ) : G^[4] (2 * g) ≤ G' g := by
  have hG := h.1
  have h2 : 2 * g ≤ G g := by
    have h1 := hG.2 g
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  calc G^[4] (2 * g) ≤ G^[4] (G g) := hG.iterate_growth_le_tower le_rfl h2
    _ = G^[5] g := (Function.iterate_succ_apply G 4 g).symm
    _ ≤ G^[G^[99] g] g := hG.iterate_growth_le_tower (by have := hG.add_le_iterate 99 g; omega) le_rfl
    _ ≤ G' g := by simpa only [Function.iterate_one, jump2] using h.2 g

end SubgroupDecompositionReduction

open SubgroupDecompositionReduction in
theorem lift_growth_stabilizer_bound : SubgroupDecompositionReduction := by
  intro hsub hPolyBound G G' hLift hT hInitialBound S g θ hS Ω C _ _ _ _ _ _ _ _ _ _ _ _ _ P o ξ Γ
  have hG : Good G := hLift.1
  have hL : Size2.BoxEstimates G := hT.1
  have hle : G^[4] (2 * g) ≤ G' g := iterate_four_double_le hLift g
  have hmono : ∀ i j, i ≤ j → G^[i] (2 * g) ≤ G^[j] (2 * g) := fun i j hij => hG.iterate_growth_le_tower hij le_rfl
  obtain ⟨Q, η, hη, hQ, hQEta, hspec⟩ := ProductCompatibility.DifferentialBasisData.exists_bounded_specialisation S hG hInitialBound Γ
  obtain ⟨t, ht⟩ := ProductCompatibility.DifferentialBasisData.exists_log_derivative_combination_expansion S Γ
  obtain ⟨H, hH, hHSpec⟩ := ProductCompatibility.DifferentialBasisData.locus_sub_eq_subgroup S hsub hPolyBound Γ t ht hη hQ hspec
  have hAlgIndep : AlgebraicIndependent ℚ (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t) :=
    Γ.basis.1
  have hgm : g ≤ G^[2] (2 * g) := (by omega : g ≤ 2 * g).trans (hG.le_growth_iterate 2 _)
  have hDegreeBound2 : ∀ l, AlgOfSize2 (G^[2] (2 * g)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)
      (ξ l) := fun l => (Γ.size l).mono hgm
  have hQs := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) hQ
  have hDegreeBound : ∀ l, AlgOfSize2 (G^[2] (2 * g)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)
      (IsScalarTower.toAlgHom S.k C Ω (η l)) := fun l => algOfSize_algebraMap_sum_elim _ (hQEta l)
  obtain ⟨o', z, hz, hzSpec, hzs⟩ :=
    S.exists_chart_sub_bounded_mono hL.independence hgm hS hAlgIndep Γ.has_transfer hQs hDegreeBound2 hDegreeBound
  have hcard : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G (G^[2] (2 * g)) ∧ S.r + 1 ≤ G (G^[2] (2 * g)) := by
    have h0 := Γ.card
    have h1 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
    have h3 : 2 * g ≤ G (G^[2] (2 * g)) := hG.le_growth_iterate 3 (2 * g)
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨T', hTIndep, hTSpec⟩ := S.exists_bounded_transcendence_basis hL.dependent hG hAlgIndep hcard.1 z hcard.2 hzs
  refine ⟨Q, η, H, _, o', z, T', hη, hQ, fun l => (hQEta l).mono ((hmono 2 4 (by norm_num)).trans hle), hspec, rfl,
    hH, hHSpec, hz, hzSpec, (S.algebraic_independent_iff_rat _).2 hTIndep, fun l => (hTSpec l).mono (le_of_eq_of_le ?_ hle)⟩
  rfl

end ArithmeticResults.LogCotangent2

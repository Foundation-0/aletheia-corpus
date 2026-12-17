/- Reading edition
States that the unit-modulus integral count bound together with root-structure properties
implies the bounded subdatum reduction statement.
-/

import P.PureShimura.B.BoundedSubdatumReductionProof
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.ShiftedBaseIndex
open Matrix NumberField Instances3
open L (harm)
open SubdataAndModularForms (hMem8)
theorem bounded_subdatum_reduction_of_count [PureShimuraBounds2.T.Sc] (unit_modulus_count_bound_holds : PureShimura2.PadicLevelBounds.T.unitModulusIntegralCountBound) (structProps : structureProperties) : PureShimura2.PadicLevelBounds.T.BoundedSubdatumReduction := by
  intro c c₁
  obtain ⟨K, unit_modulus_count_bound_holds⟩ := unit_modulus_count_bound_holds (c * c₁)
  refine ⟨0, fun C C' _ => ⟨(c₁ + 3 * K) * c₁, fun D D' i q s τ q₁ κ N h => ?_⟩⟩
  have := finiteDimensional_sup_sup s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := embeddingPair_of_reduction κ.b s.proj2.1.fa.2.2.1
  have z := preservesToralSplit_of_structure s structProps
  have g : ∀ d ∈ Q κ.D₁, harm κ.D₁.L (hMem8 d.1) ∧ κ.b.J * κ.b.J' * hMem8 d.1 = hMem8 d.1 * (κ.b.J * κ.b.J') := fun d m =>
    (CellAssignment.mem_G_iff.1 (CellAssignment.map_mem_lieGroup2 (Rat.castHom ℂ) m.1)).imp id fun h => h _ p.d
  have u : ∀ d d' : FiniteGrowthAlgebra κ.D₁.n, hMem8 (d * d').1 = hMem8 d.1 * hMem8 d'.1 := fun d d' => map_mul8 (Rat.castHom ℂ) d.1 d'.1
  have o : ∀ d : FiniteGrowthAlgebra κ.D₁.n, hMem8 d.1 * hMem8 d⁻¹.1 = 1 := fun d => by rw [← u, mul_inv_cancel]; exact map_one10 (Rat.castHom ℂ)
  refine (encard_le_card_mul_pow_of_smul_rel (fun A (φ : Fin s.R'.m → Fin s.R'.m) => ∀ k, ∃ c : ℂ, A *ᵥ s.R'.z k = c • κ.b.J *ᵥ s.R'.z (φ k))
    (fun A k => A *ᵥ s.R'.z k) (unit_modulus_count_bound_holds _ (N * N) ((IntermediateField.finrank_sup_le _ _).trans
      (Nat.mul_le_mul s.mem_roots_map_of_eval_eq_zero.2.2 κ.num.2.2.1)) (mul_pos h h)) ?_ ?_ ?_).trans (Nat.cast_le.2 ?_)
  · rintro _ ⟨d, m, -, a, rfl⟩
    have : ∀ k, ∃ j, ∃ c : ℂ, (hMem8 d⁻¹.1 * κ.b.J * i.e) *ᵥ s.R'.z k = c • κ.b.J *ᵥ s.R'.z j := fun k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      obtain w | w := z.2 k <;> rw [w]
      exacts [exists_root_vector_image_eq_smul s.R' p (g _ (inv_mem m)).1 (mul_eq_one_comm.1 (o d)) (g _ (inv_mem m)).2 a k w, ⟨k, 0, by simp⟩]
    exact Classical.skolem.1 this
  · rintro _ ⟨d, m, ⟨-, -, _, B, -, hB⟩, -, rfl⟩ _ ⟨d', m', ⟨-, -, A, _, hA, -⟩, -, rfl⟩ φ a a' k
    obtain ⟨x, a⟩ := a k
    obtain ⟨x', a'⟩ := a' k
    simp only [← mulVec_mulVec] at a a' ⊢
    by_cases w0 : κ.b.J *ᵥ i.e *ᵥ s.R'.z k = 0
    · exact ⟨1, ⟨one_mem _, (isIntegral_natCast _).mul isIntegral_one, fun σ => by rw [map_one, norm_one]⟩, by
        rw [w0, mulVec_zero, mulVec_zero, smul_zero]⟩
    have w := (z.2 k).resolve_right fun w => w0 (by rw [w, mulVec_zero])
    rw [w] at a a' w0 ⊢
    have n0 : ∀ (d : FiniteGrowthAlgebra κ.D₁.n) (x : ℂ), hMem8 d⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k = x • κ.b.J *ᵥ s.R'.z (φ k) → x ≠ 0 := fun d x a x0 =>
      w0 (by rw [← one_mulVec (κ.b.J *ᵥ _), ← o d, ← mulVec_mulVec, a, x0, zero_smul, mulVec_zero])
    have e : hMem8 d⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k = (x / x') • hMem8 d'⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k := by
      rw [a, a', smul_smul, div_mul_cancel₀ _ (n0 _ _ a')]
    have r := s.mem_roots_map_of_eval_eq_zero.2.1.pr k
    obtain ⟨l, hl⟩ := exists_proj_eq_smul_rootVector s.R' (s.R'.conjIndex2 k) (powAct ∘ s.R'.z k)
    rw [← show (s.R'.π k).map powAct = _ from r.2.2.2.2.1, ← comp_mulVec_eq_map_mulVec, (s.R'.consequence_of_common_and_shared k).2.1] at hl
    refine ⟨_, norm_charpoly_root_le (intStep s) (H := A * B) ((CellAssignment.mul_supported (Int.castRingHom ℚ) A B).trans (show Transfer4.queryKey A * Transfer4.queryKey B = _ by
      rw [hA, hB, smul_mul_smul_comm, Units.val_mul, coe_units_inv, Nat.cast_mul])) (g _ (mul_mem m' (inv_mem m))).1 w0
      (inv2 (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 a b)) fun j =>
        (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F) (r.2.2.2.1 j)) (μ := l * -2)
      (mul_ne_zero (fun hScalarZero => (s.R'.consequence_of_common_and_shared k).1 (CellAssignment.comp_injective4 powAct (by rw [← hl, hScalarZero, zero_smul, CellAssignment.valuation_pointX_nonneg_of_torsion]))) (by norm_num))
      (div_ne_zero (n0 _ _ a) (n0 _ _ a')) ?_ ?_, e⟩
    · rw [comp_mulVec_eq_map_mulVec, map_eq_self_of_entries_fixed powAct κ.b.rat.1 fun z m => (s.fl.1.2 z m powAct).2, ← hl, ← embed_ad_mulVec_eq_ad_embed_mulVec p, ← embed_ad_mulVec_eq_ad_embed_mulVec p, mulVec_smul, mulVec_smul, traceOrthogonalCenter,
        smul_smul, mulVec_smul]
    · rw [u, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, o, one_mulVec]
  · rintro _ ⟨d, m, -, -, rfl⟩ _ ⟨d', m', -, -, rfl⟩ e
    have : ∀ d ∈ Q κ.D₁, ∀ a b, (hMem8 d⁻¹.1 * κ.b.J) *ᵥ ad D.L ℂ a *ᵥ b =
        ad κ.D₁.L ℂ ((hMem8 d⁻¹.1 * κ.b.J) *ᵥ a) *ᵥ (hMem8 d⁻¹.1 * κ.b.J) *ᵥ b := fun d m a b => by
      simp only [← mulVec_mulVec, embed_ad_mulVec_eq_ad_embed_mulVec p, (g _ (inv_mem m)).1.monoElt]
    exact mul_idem_eq_of_root_agree s.R' s.proj2.2.2.1.1 z (this d m) (this d' m') (congrFun e)
  · rw [Fintype.card_fun, Fintype.card_fin]
    exact pow_mul_divisors_card_pow_le ((card s.R').trans (κ.b.quarterMin.2.2.1.2.1.ge.trans ((rank_le_height _).trans (Nat.le_of_add_right_le κ.num.2.1)))) h
end PureShimura2.PadicLevelBounds.ShiftedBaseIndex

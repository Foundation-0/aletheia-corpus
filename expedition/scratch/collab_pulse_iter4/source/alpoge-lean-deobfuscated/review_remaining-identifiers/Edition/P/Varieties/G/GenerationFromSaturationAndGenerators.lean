/- Reading edition
Combines saturation laws, generator laws, field extension laws, a Cramer quotient bound
and a combination system to prove the generation statement for projective varieties.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness
import P.Varieties.U.UniquenessOfLocalNormalForms

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties2

theorem generates_of_saturation_laws : SaturationLaws → GeneratorLaws → FieldExtensionLaws → JacobianDerivationLaws → LocalAlgebraicityStatement → CompleteIntersectionCriterion := by
  intro hGenStructure gb fb cr hRestrictCond N c k J _ _ _ G rk combinedGens L _ φ x on
  classical
  obtain ⟨ι, κ, hΔ⟩ := rk L φ x on
  haveI : CharZero L := charZero_of_injective_ringHom φ.injective
  obtain ⟨hScaledBound, hTagCapacity, -⟩ := (gb N k J G).2.2.2 L φ
  have hIndexCardBound := ((gb N k (Fin c) (G ∘ ι)).2.2.2 L φ).1
  obtain ⟨s1, s2, -, hGenMember, -⟩ := hGenStructure N L (gen (quarterMin φ G))
  obtain ⟨-, -, -, -, -, -, hGenFinal⟩ := hGenStructure N k (gen G)
  have d : eval x (jacobianMinor (quarterMin φ (G ∘ ι)) id κ) ≠ 0 := by
    rw [show jacobianMinor (quarterMin φ (G ∘ ι)) id κ = jacobianMinor (quarterMin φ G) ι κ from rfl, hTagCapacity, eval_map]
    exact hΔ
  have hPointCond : On2 (gen (quarterMin φ G)) (RingHom.id L) x := by
    rw [hScaledBound]
    exact ((hGenFinal L φ).2.1 L (RingHom.id L) x).1.2 (by rwa [RingHom.id_comp])
  have hEvalZero : ∀ f ∈ hom_isSaturated (gen (quarterMin φ G)), eval x f = 0 := fun f hf =>
    (eval₂_id f).symm.trans (((hGenMember L (RingHom.id L) x).1.2 hPointCond).2 f hf)
  have mem : ∀ l, quarterMin φ G l ∈ hom_isSaturated (gen (quarterMin φ G)) := fun l => s1 (Ideal.subset_span ⟨l, rfl⟩)
  have hW : ∀ j, ∀ f ∈ hom_isSaturated (gen (quarterMin φ G)), ∑ i, pderiv i f * jacobianDerivation3 (quarterMin φ (G ∘ ι)) κ j (X i) ∈ hom_isSaturated (gen (quarterMin φ G)) := fun j => by
    have a : ∀ f ∈ gen (quarterMin φ G), ∑ i, pderiv i f * jacobianDerivation3 (quarterMin φ (G ∘ ι)) κ j (X i) ∈ hom_isSaturated (gen (quarterMin φ G)) := fun f hf => by
      refine Submodule.span_induction
        (p := fun f _ => ∑ i, pderiv i f * jacobianDerivation3 (quarterMin φ (G ∘ ι)) κ j (X i) ∈ hom_isSaturated (gen (quarterMin φ G))) ?_ (by simp)
        (fun a b _ _ ha hb => ?_) (fun a b hb h => ?_) hf
      · rintro _ ⟨l, rfl⟩
        have e : jacobianDerivation3 (quarterMin φ (G ∘ ι)) κ j (quarterMin φ G l) =
            jacobianMinor (quarterMin φ G) (Fin.cons l ι : Fin (c + 1) → J) (Fin.cons j κ : Fin (c + 1) → Fin N) :=
          congrArg Matrix.det (Matrix.ext fun a b => Fin.cases rfl (fun _ => rfl) a)
        rw [← (cr N c L _ κ j).1, e, hTagCapacity, hScaledBound]
        exact (hGenFinal L φ).1 (Ideal.mem_map_of_mem _ (combinedGens _ _))
      · simp only [map_add, add_mul, Finset.sum_add_distrib]
        exact Ideal.add_mem _ ha hb
      · rw [smul_eq_mul, LocalNormalFormUniqueness.weighted_pderiv_sum_mul]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ (s1 hb))
    intro f hf
    refine s2.le (show IsSaturated2 (hom_isSaturated (gen (quarterMin φ G))) _ from fun l => ?_)
    obtain ⟨e, he⟩ := (show IsSaturated2 _ f from hf) l
    have := a _ he
    rw [LocalNormalFormUniqueness.weighted_pderiv_sum_mul] at this
    exact ⟨e, (Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hf)).1 this⟩
  obtain ⟨hFirstCond, hSaturation⟩ := hRestrictCond N c L (quarterMin φ (G ∘ ι)) κ x (fun i => hEvalZero _ (mem (ι i))) d
  have le : gen (quarterMin φ (G ∘ ι)) ≤ hom_isSaturated (gen (quarterMin φ G)) := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact mem (ι i))
  have hUnitMultiple : ∀ l, ∃ h, eval x h ≠ 0 ∧ h * quarterMin φ G l ∈ gen (quarterMin φ (G ∘ ι)) := fun l => hSaturation _ _ fun r => by
    obtain ⟨q, hqMem, hqSpec⟩ := hFirstCond (quarterMin φ G l) r
    have := LocalNormalFormUniqueness.eq_zero_of_translate_mem_sup_ker_pow κ x _ d (fun j i => jacobianDerivation3 (quarterMin φ (G ∘ ι)) κ j (X i)) (fun j => (cr N c L _ κ j).2.2.1) _ hEvalZero hW r q hqMem
      ((Submodule.sub_mem_iff_right _ (Ideal.mem_sup_left (mem l))).1 (sup_le_sup_right le _ hqSpec))
    rwa [this, map_zero, sub_zero] at hqSpec
  choose h h1 h2 using hUnitMultiple
  letI := φ.toAlgebra
  have hProdMem := fun π => (fb N k L (gen (G ∘ ι))).2.2 Unit J (fun j _ => G j) (fun _ => ∏ l, h l) π fun j => by
    rw [Fintype.sum_unique]
    show quarterMin φ G j * ∏ l, h l ∈ (gen (G ∘ ι)).map (map φ)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_comm, mul_assoc]
    exact hIndexCardBound.le (Ideal.mul_mem_left _ _ (h2 j))
  choose g g1 g2 using hProdMem
  obtain ⟨π, hπ⟩ := LocalNormalFormUniqueness.exists_functional_eval_ne_zero x (∏ l, h l) (by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => h1 l) (fun π => g π ()) fun π => g1 π ()
  refine ⟨ι, κ, g π (), fun j => ?_, ?_⟩
  · have := g2 π j
    rwa [Fintype.sum_unique, mul_comm] at this
  · rw [eval₂_mul]
    exact mul_ne_zero hπ hΔ

end ProjectiveVarieties2

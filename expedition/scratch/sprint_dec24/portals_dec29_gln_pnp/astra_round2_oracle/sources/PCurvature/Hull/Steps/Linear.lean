import PCurvature.Hull.Words.Defs
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
namespace PCurvatureTheory.Hull.Steps
open NumberField Module Matrix Submodule

variable {F K ι ι' : Type} [Field F] [Field K] (e : F →+* K)

def extend (Z : Submodule F (ι → F)) : Submodule K (ι → K) := span K ((e ∘ ·) '' (Z : Set (ι → F)))

theorem extend_mono : Monotone (extend (ι := ι) e) := fun _ _ h => span_mono (Set.image_mono h)

theorem extend_span (S : Set (ι → F)) : extend e (span F S) = span K ((e ∘ ·) '' S) :=
  le_antisymm (span_le.2 (image_span_subset_span (σ₁₂ := e) ⟨⟨(e ∘ ·), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩ S))
    (span_mono (Set.image_mono subset_span))

theorem extend_sup (Y Z : Submodule F (ι → F)) : extend e (Y ⊔ Z) = extend e Y ⊔ extend e Z := by
  conv_lhs => rw [← Y.span_eq, ← Z.span_eq, ← span_union, extend_span, Set.image_union, span_union]
  rfl

variable [Fintype ι]

theorem extend_range (M : Matrix ι' ι F) : extend e (LinearMap.range M.mulVecLin) = LinearMap.range (M.map e).mulVecLin := by
  rw [range_mulVecLin, range_mulVecLin, extend_span, ← Set.range_comp]; rfl

theorem extend_map (M : Matrix ι' ι F) (Z : Submodule F (ι → F)) : extend e (Z.map M.mulVecLin) = (extend e Z).map (M.map e).mulVecLin := by
  rw [extend, extend, map_span, map_coe, Set.image_image, Set.image_image]
  congr! 2; ext; simp [RingHom.map_mulVec]

@[simp] theorem finrank_extend (Z : Submodule F (ι → F)) : finrank K (extend e Z) = finrank F Z := by
  let := e.toAlgebra
  let b := finBasis F Z
  have : Z = span F (.range (Z.subtype ∘ b)) := by rw [Set.range_comp, ← map_span]; simp
  conv_lhs => rw [this, extend_span, ← Set.range_comp]
  exact (finrank_span_eq_card ((linearIndependent_algebraMap_comp_iff (S := K)).2 (b.linearIndependent.map' _ Z.ker_subtype))).trans (by simp)

theorem extend_ker [Fintype ι'] (M : Matrix ι' ι F) : extend e (LinearMap.ker M.mulVecLin) = LinearMap.ker (M.map e).mulVecLin := by
  refine eq_of_le_of_finrank_le (span_le.2 ?_) ?_
  · rintro _ ⟨x, h : M *ᵥ x = 0, rfl⟩
    exact funext fun _ => by simp [← RingHom.map_mulVec, h]
  have a := M.mulVecLin.finrank_range_add_finrank_ker
  have b := (M.map e).mulVecLin.finrank_range_add_finrank_ker
  rw [← extend_range] at b
  simp only [finrank_extend, finrank_fintype_fun_eq_card] at *; omega

theorem exists_rows {S : Set (ι → F)} (z : 0 ∈ S) : ∃ M : Matrix ι ι F, (∀ u, M u ∈ S) ∧ span F (.range M.row) = span F S := by
  classical
  obtain ⟨B, l, s, i⟩ := exists_linearIndependent F S
  have := i.setFinite.fintype
  obtain ⟨f⟩ : Nonempty (B ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using i.fintype_card_le_finrank)
  have m u : Function.extend f Subtype.val 0 u ∈ S := by rw [Function.extend_def]; split; exacts [l (Subtype.prop _), z]
  exact ⟨_, m, le_antisymm (span_mono (Set.range_subset_iff.2 m)) (s ▸ span_mono fun x h => ⟨f ⟨x, h⟩, f.injective.extend_apply ..⟩)⟩

omit [Fintype ι]
variable [NumberField F] {r s : ℝ} {x y : ι → F}

theorem house_le {c : F} : house c ≤ r ↔ ∀ σ : F →+* ℂ, ‖σ c‖ ≤ r := pi_norm_le_iff_of_nonempty _

theorem low_mono (h : Low r x) (l : r ≤ s) : Low s x := fun k => ⟨(h k).1, (h k).2.trans l⟩

theorem low_zero (l : 0 ≤ r) : Low r (0 : ι → F) := fun _ => ⟨isIntegral_zero, by simp [house_le, l]⟩

theorem low_mulVec [Fintype ι] {M : Matrix ι' ι F} (h : ∀ u, Low r (M u)) (k : Low s x) : Low (Fintype.card ι * (r * s)) (M *ᵥ x) := fun u =>
  ⟨.sum _ fun v _ => (h u v).1.mul (k v).1, (house_sum_le_sum_house ..).trans <| (Finset.sum_le_sum fun v _ => (house_mul_le ..).trans
    (mul_le_mul (h u v).2 (k v).2 (house_nonneg _) ((house_nonneg _).trans (h u v).2))).trans (by simp)⟩

end PCurvatureTheory.Hull.Steps

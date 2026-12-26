/- Reading edition
Constructs an addition law for coordinates tensored with their field conjugates and proves
that the stated coordinate span condition persists with the same bound.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.ConjugateTensorLaws
open Module Matrix

variable {ι T : Type}

theorem tensor_pow_conjugate_tensor (s : Q ≃+* Q) (e : ℕ) (u u' : ι → Q) :
    tensorPower e (toTensor2 u (s ∘ u')) = fun W => tensorPower e u (Prod.fst ∘ W) * s (tensorPower e u' (Prod.snd ∘ W)) := by
  funext W
  simp only [tensorPower, toTensor2, Function.comp_apply, map_prod, Finset.prod_mul_distrib]

theorem tensor_pow_conjugate_pair (x : T → ι → Q) (s : Q ≃+* Q) (e : ℕ) (p : T × T) :
    tensorPower e (hGram x s p) = fun W => tensorPower e (x p.1) (Prod.fst ∘ W) * s (tensorPower e (x p.2) (Prod.snd ∘ W)) :=
  tensor_pow_conjugate_tensor s e (x p.1) (x p.2)

def pairedWordEquiv (ι : Type) : ((Fin 2 → ι) × (Fin 2 → ι)) × ((Fin 2 → ι) × (Fin 2 → ι)) ≃
    (Fin 2 → ι × ι) × (Fin 2 → ι × ι) where
  toFun v := (fun i => (v.1.1 i, v.2.1 i), fun i => (v.1.2 i, v.2.2 i))
  invFun W := ((Prod.fst ∘ W.1, Prod.fst ∘ W.2), (Prod.snd ∘ W.1, Prod.snd ∘ W.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_mul_map_sum_eq_sum_conjugate_tensor [Fintype ι] (s : Q ≃+* Q) (F G : (Fin 2 → ι) × (Fin 2 → ι) → Q) :
    (∑ V, F V) * s (∑ V, G V) = ∑ W : (Fin 2 → ι × ι) × (Fin 2 → ι × ι),
      F (Prod.fst ∘ W.1, Prod.fst ∘ W.2) * s (G (Prod.snd ∘ W.1, Prod.snd ∘ W.2)) := by
  rw [map_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (pairedWordEquiv ι) _ _ (fun _ => rfl)

def conjugateTensorDistribution [Fintype ι] (L : BiquadraticMatrix ι) (s : Q ≃+* Q) : BiquadraticMatrix (ι × ι) :=
  Matrix.of fun k W => L (k.1.1, k.2.1) (Prod.fst ∘ W.1, Prod.fst ∘ W.2) *
    s (L (k.1.2, k.2.2) (Prod.snd ∘ W.1, Prod.snd ∘ W.2))

theorem conjugate_tensor_law_apply [Fintype ι] (L : BiquadraticMatrix ι) (s : Q ≃+* Q) (u u' w w' : ι → Q) (k : (ι × ι) × (ι × ι)) :
    extendedGroupLaw (conjugateTensorDistribution L s) (toTensor2 u (s ∘ u')) (toTensor2 w (s ∘ w')) k =
      extendedGroupLaw L u w (k.1.1, k.2.1) * s (extendedGroupLaw L u' w' (k.1.2, k.2.2)) := by
  simp only [extendedGroupLaw, tensor_pow_conjugate_tensor]
  simp only [Matrix.mulVec, dotProduct, conjugateTensorDistribution, Matrix.of_apply, toTensor2]
  rw [sum_mul_map_sum_eq_sum_conjugate_tensor]
  refine Fintype.sum_congr _ _ (fun W => ?_)
  simp only [map_mul]
  ring

theorem conjugate_tensor_addition_law [Fintype ι] [AddCommGroup T] (x : T → ι → Q) (L : BiquadraticMatrix ι) (s : Q ≃+* Q)
    (h : ProjectiveAdditionLaw x L) : ProjectiveAdditionLaw (hGram x s) (conjugateTensorDistribution L s) where
  ne p := by
    intro h0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h.ne p.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (h.ne p.2)
    have h1 := congrFun h0 (i, j)
    simp only [hGram, toTensor2, Function.comp_apply, Pi.zero_apply] at h1 hi hj
    exact mul_ne_zero hi ((map_ne_zero s).2 hj) h1
  add p q := by
    obtain ⟨c₁, hc₁, e₁⟩ := h.add p.1 q.1
    obtain ⟨c₂, hc₂, e₂⟩ := h.add p.2 q.2
    refine ⟨c₁ * s c₂, mul_ne_zero hc₁ ((map_ne_zero s).2 hc₂), ?_⟩
    funext k
    simp only [hGram]
    rw [conjugate_tensor_law_apply, e₁, e₂]
    simp only [Pi.smul_apply, smul_eq_mul, toTensor2, Function.comp_apply, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, map_mul]
    ring

def conjugateTensor (s : Q ≃+* Q) (f g : T → Q) : T × T → Q := fun z => f z.1 * s (g z.2)

theorem twisted_product_mem_span_image2 (s : Q ≃+* Q) (A : Set (T → Q)) {f g : T → Q}
    (hf : f ∈ Submodule.span Q A) (hg : g ∈ Submodule.span Q A) :
    conjugateTensor s f g ∈ Submodule.span Q (Set.image2 (conjugateTensor s) A A) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    induction hg using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span ⟨f, hf, g, hg, rfl⟩
    | zero =>
      have e : conjugateTensor s f (0 : T → Q) = 0 := by
        funext z; simp only [conjugateTensor, Pi.zero_apply, map_zero, mul_zero]
      rw [e]; exact Submodule.zero_mem _
    | add g₁ g₂ _ _ h₁ h₂ =>
      have e : conjugateTensor s f (g₁ + g₂) = conjugateTensor s f g₁ + conjugateTensor s f g₂ := by
        funext z; simp only [conjugateTensor, Pi.add_apply, map_add]; ring
      rw [e]; exact Submodule.add_mem _ h₁ h₂
    | smul c g _ h =>
      have e : conjugateTensor s f (c • g) = s c • conjugateTensor s f g := by
        funext z; simp only [conjugateTensor, Pi.smul_apply, smul_eq_mul, map_mul]; ring
      rw [e]; exact Submodule.smul_mem _ _ h
  | zero =>
    have e : conjugateTensor s (0 : T → Q) g = 0 := by
      funext z; simp only [conjugateTensor, Pi.zero_apply, zero_mul]
    rw [e]; exact Submodule.zero_mem _
  | add f₁ f₂ _ _ h₁ h₂ =>
    have e : conjugateTensor s (f₁ + f₂) g = conjugateTensor s f₁ g + conjugateTensor s f₂ g := by
      funext z; simp only [conjugateTensor, Pi.add_apply]; ring
    rw [e]; exact Submodule.add_mem _ h₁ h₂
  | smul c f _ h =>
    have e : conjugateTensor s (c • f) g = c • conjugateTensor s f g := by
      funext z; simp only [conjugateTensor, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ _ h

theorem twisted_product_span_congr (s : Q ≃+* Q) {A B : Set (T → Q)} (h : Submodule.span Q A = Submodule.span Q B) :
    Submodule.span Q (Set.image2 (conjugateTensor s) A A) = Submodule.span Q (Set.image2 (conjugateTensor s) B B) := by
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨f, hf, g, hg, rfl⟩
  · exact twisted_product_mem_span_image2 s B (by rw [← h]; exact Submodule.subset_span hf) (by rw [← h]; exact Submodule.subset_span hg)
  · exact twisted_product_mem_span_image2 s A (by rw [h]; exact Submodule.subset_span hf) (by rw [h]; exact Submodule.subset_span hg)

theorem range_eq_image2_of_joint_surjective {I K α γ : Type} (gy : I → γ) (projection5 : K → α) (F : α → α → γ) (p q : I → K)
    (h : ∀ J, gy J = F (projection5 (p J)) (projection5 (q J))) (hs : ∀ k₁ k₂, ∃ J, p J = k₁ ∧ q J = k₂) :
    Set.range gy = Set.image2 F (Set.range projection5) (Set.range projection5) := by
  ext y; constructor
  · rintro ⟨J, rfl⟩; exact ⟨_, ⟨p J, rfl⟩, _, ⟨q J, rfl⟩, (h J).symm⟩
  · rintro ⟨_, ⟨k₁, rfl⟩, _, ⟨k₂, rfl⟩, rfl⟩
    obtain ⟨J, h₁, h₂⟩ := hs k₁ k₂
    exact ⟨J, by rw [h, h₁, h₂]⟩

theorem conjugate_tensor_preserves_span_bound [AddCommGroup T] (x : T → ι → Q) (s : Q ≃+* Q) (C : ℕ) (h : HasRowSpanning x C) :
    HasRowSpanning (hGram x s) C := by
  intro ν a b hb
  obtain ⟨c, hc, hcSpec⟩ := h ν a b hb
  refine ⟨fun z => c z.1 * s (c z.2), fun z => mul_ne_zero (hc _) ((map_ne_zero s).2 (hc _)), ?_⟩
  have e1 : Set.range (fun (J : (Fin a → ι × ι) × (Fin b → ι × ι)) (z : T × T) =>
        c z.1 * s (c z.2) * row (hGram x s) (2 ^ ν) a b z J) =
      Set.image2 (conjugateTensor s) (Set.range fun (J : (Fin a → ι) × (Fin b → ι)) (z : T) => c z * row x (2 ^ ν) a b z J)
        (Set.range fun (J : (Fin a → ι) × (Fin b → ι)) (z : T) => c z * row x (2 ^ ν) a b z J) := by
    refine range_eq_image2_of_joint_surjective _ _ _ (fun J => (Prod.fst ∘ J.1, Prod.fst ∘ J.2)) (fun J => (Prod.snd ∘ J.1, Prod.snd ∘ J.2))
      (fun J => ?_) (fun k₁ k₂ => ⟨(fun i => (k₁.1 i, k₂.1 i), fun i => (k₁.2 i, k₂.2 i)), rfl, rfl⟩)
    funext z
    simp only [conjugateTensor, row, tensor_pow_conjugate_pair]
    simp only [toTensor2, Prod.smul_fst, Prod.smul_snd, map_mul]
    ring
  have e2 : Set.range (fun (w : Fin (a * 4 ^ ν + b) → ι × ι) (z : T × T) => tensorPower (a * 4 ^ ν + b) (hGram x s z) w) =
      Set.image2 (conjugateTensor s) (Set.range fun (w : Fin (a * 4 ^ ν + b) → ι) (z : T) => tensorPower (a * 4 ^ ν + b) (x z) w)
        (Set.range fun (w : Fin (a * 4 ^ ν + b) → ι) (z : T) => tensorPower (a * 4 ^ ν + b) (x z) w) := by
    refine range_eq_image2_of_joint_surjective _ _ _ (fun w => Prod.fst ∘ w) (fun w => Prod.snd ∘ w)
      (fun w => ?_) (fun k₁ k₂ => ⟨fun i => (k₁ i, k₂ i), rfl, rfl⟩)
    funext z
    simp only [conjugateTensor, tensor_pow_conjugate_pair]
  show Submodule.span Q (Set.range fun (J : (Fin a → ι × ι) × (Fin b → ι × ι)) (z : T × T) =>
        c z.1 * s (c z.2) * row (hGram x s) (2 ^ ν) a b z J) =
      Submodule.span Q (Set.range fun (w : Fin (a * 4 ^ ν + b) → ι × ι) (z : T × T) =>
        tensorPower (a * 4 ^ ν + b) (hGram x s z) w)
  rw [e1, e2]
  exact twisted_product_span_congr s hcSpec

end CanonicalHeights2.P.ConjugateTensorLaws

theorem CanonicalHeights2.P.toTensor2 : CanonicalHeights2.TwistedTensorAdditionAndSpans := by
  intro ι T _ _ x L s hc
  exact ⟨⟨_, CanonicalHeights2.P.ConjugateTensorLaws.conjugate_tensor_addition_law x L s hc⟩, fun C h => CanonicalHeights2.P.ConjugateTensorLaws.conjugate_tensor_preserves_span_bound x s C h⟩

/- Reading edition
Defines the rational ratio of relative indices for commensurable subgroups, proves it is
multiplicative, positive and invariant under injective maps, and derives an index identity
when conjugation by t is inverted by w.
-/

import Mathlib
import P.PureShimura.P.PadicLieGroupUnipotentApproximationFramework

set_option autoImplicit false

namespace PureShimura2.PadicLevelBounds

section MatrixAux
variable {Z : Type} [Group Z]

noncomputable def relIndexRatio (A B : Subgroup Z) : ℚ := (B.relIndex A : ℚ) / (A.relIndex B : ℚ)

def IsCommensurable (A B : Subgroup Z) : Prop := B.relIndex A ≠ 0 ∧ A.relIndex B ≠ 0

theorem commensurable_symm {A B : Subgroup Z} (h : IsCommensurable A B) : IsCommensurable B A := ⟨h.2, h.1⟩

theorem commensurable_trans {A B C : Subgroup Z} (h : IsCommensurable A B) (h' : IsCommensurable B C) : IsCommensurable A C :=
  ⟨Subgroup.relIndex_ne_zero_trans h'.1 h.1, Subgroup.relIndex_ne_zero_trans h.2 h'.2⟩

theorem relIndexRatio_eq_of_common (D A B : Subgroup Z) (hA : D ≤ A) (hB : D ≤ B) (hDA : D.relIndex A ≠ 0) :
    relIndexRatio A B = (D.relIndex A : ℚ) / (D.relIndex B : ℚ) := by
  have e1 := Subgroup.relIndex_mul_relIndex D (A ⊓ B) A (le_inf hA hB) inf_le_left
  have e2 := Subgroup.relIndex_mul_relIndex D (A ⊓ B) B (le_inf hA hB) inf_le_right
  rw [Subgroup.inf_relIndex_left] at e1
  rw [Subgroup.inf_relIndex_right] at e2
  have hx : (D.relIndex (A ⊓ B) : ℚ) ≠ 0 := by
    intro h0
    apply hDA
    rw [← e1]
    simp only [Nat.cast_eq_zero] at h0
    simp [h0]
  unfold relIndexRatio
  rw [← e1, ← e2, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hx]

theorem relIndexRatio_mul {A B C : Subgroup Z} (h : IsCommensurable A B) (h' : IsCommensurable B C) :
    relIndexRatio A B * relIndexRatio B C = relIndexRatio A C := by
  have hAC := commensurable_trans h h'
  set D := A ⊓ B ⊓ C with hD
  have dA : D.relIndex A ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero (by simp [Subgroup.relIndex_self]) h.1) hAC.1
  have hRelIndexBNeZero : D.relIndex B ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero h.2 (by simp [Subgroup.relIndex_self])) h'.1
  have hRelIndexCNeZero : D.relIndex C ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero hAC.2 h'.2) (by simp [Subgroup.relIndex_self])
  have hDLeA : D ≤ A := inf_le_left.trans inf_le_left
  have hDLeB : D ≤ B := inf_le_left.trans inf_le_right
  have hDLeC : D ≤ C := inf_le_right
  rw [ relIndexRatio_eq_of_common D A B hDLeA hDLeB dA, relIndexRatio_eq_of_common D B C hDLeB hDLeC hRelIndexBNeZero, relIndexRatio_eq_of_common D A C hDLeA hDLeC dA]
  have : (D.relIndex B : ℚ) ≠ 0 := by exact_mod_cast hRelIndexBNeZero
  field_simp

theorem relIndexRatio_mul_symm {A B : Subgroup Z} (h : IsCommensurable A B) : relIndexRatio A B * relIndexRatio B A = 1 := by
  unfold relIndexRatio
  have a : (B.relIndex A : ℚ) ≠ 0 := by exact_mod_cast h.1
  have b : (A.relIndex B : ℚ) ≠ 0 := by exact_mod_cast h.2
  field_simp

theorem relIndexRatio_pos {A B : Subgroup Z} (h : IsCommensurable A B) : 0 < relIndexRatio A B := by
  unfold relIndexRatio
  have a : (0 : ℚ) < B.relIndex A := by exact_mod_cast Nat.pos_of_ne_zero h.1
  have b : (0 : ℚ) < A.relIndex B := by exact_mod_cast Nat.pos_of_ne_zero h.2
  positivity

theorem relIndexRatio_map_injective (f : Z →* Z) (hf : Function.Injective f) (A B : Subgroup Z) :
    relIndexRatio (A.map f) (B.map f) = relIndexRatio A B := by
  unfold relIndexRatio
  rw [Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_map_map_of_injective _ _ hf]

theorem commensurable_map_injective (f : Z →* Z) (hf : Function.Injective f) {A B : Subgroup Z} (h : IsCommensurable A B) :
    IsCommensurable (A.map f) (B.map f) := by
  unfold IsCommensurable
  rw [Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_map_map_of_injective _ _ hf]
  exact h

abbrev conjHom2 (z : Z) : Z →* Z := (MulAut.conj z).toMonoidHom

theorem conjHom_injective (z : Z) : Function.Injective (conjHom2 z) := (MulAut.conj z).injective

theorem conjHom_comp (a b : Z) : (conjHom2 b).comp (conjHom2 a) = conjHom2 (b * a) := by
  ext x
  simp [MulAut.conj_apply, mul_assoc]

theorem map_conjHom_map (K : Subgroup Z) (a b : Z) : (K.map (conjHom2 a)).map (conjHom2 b) = K.map (conjHom2 (b * a)) := by
  rw [Subgroup.map_map, conjHom_comp]

theorem map_conjHom_one (K : Subgroup Z) : K.map (conjHom2 1) = K := by
  have : conjHom2 (1 : Z) = MonoidHom.id Z := by
    ext x
    simp [MulAut.conj_apply]
  rw [this, Subgroup.map_id]

end MatrixAux

theorem relIndex_conj_inversion : RelIndexConjInversion := by
  intro Z _ K S t w hw hK hS hSK
  intro K₂
  have hMapProperty2 : ∀ z : Z, IsCommensurable K (K.map (conjHom2 z)) := by
    intro z
    refine ⟨?_, hK z⟩
    have h := Subgroup.relIndex_map_map_of_injective K (K.map (conjHom2 z⁻¹)) (conjHom_injective z)
    rw [ map_conjHom_map, mul_inv_cancel, map_conjHom_one] at h
    rw [h]
    exact hK z⁻¹
  have cm2 : ∀ a b : Z, IsCommensurable (K.map (conjHom2 a)) (K.map (conjHom2 b)) := fun a b =>
    commensurable_trans (commensurable_symm (hMapProperty2 a)) (hMapProperty2 b)
  have exists_field_for_imaginary_conjugates : IsCommensurable K S := ⟨hSK, hS⟩
  set δ := relIndexRatio (K.map (conjHom2 t)) K with hδ
  have s1 : relIndexRatio (K.map (conjHom2 t⁻¹)) K = relIndexRatio K (K.map (conjHom2 t)) := by
    rw [← relIndexRatio_map_injective (conjHom2 t) (conjHom_injective t), map_conjHom_map, mul_inv_cancel, map_conjHom_one]
  have s1' : δ * relIndexRatio (K.map (conjHom2 t⁻¹)) K = 1 := by
    rw [s1]; exact relIndexRatio_mul_symm (commensurable_symm (hMapProperty2 t))
  have s2 : relIndexRatio (K.map (conjHom2 (w * t * w⁻¹))) K = δ := by
    rw [← relIndexRatio_map_injective (conjHom2 w⁻¹) (conjHom_injective w⁻¹), map_conjHom_map,
      show w⁻¹ * (w * t * w⁻¹) = t * w⁻¹ by group]
    have m1 := relIndexRatio_mul (cm2 (t * w⁻¹) t) (commensurable_symm (hMapProperty2 t))
    have hMulInvRelation := relIndexRatio_mul (commensurable_symm (hMapProperty2 (t * w⁻¹))) (hMapProperty2 w⁻¹)
    rw [← hMulInvRelation, ← m1]
    have e : relIndexRatio (K.map (conjHom2 (t * w⁻¹))) (K.map (conjHom2 t)) = relIndexRatio (K.map (conjHom2 w⁻¹)) K := by
      rw [← relIndexRatio_map_injective (conjHom2 t) (conjHom_injective t) (K.map (conjHom2 w⁻¹)) K, map_conjHom_map]
    rw [e, mul_comm (relIndexRatio _ K) δ, mul_assoc, relIndexRatio_mul_symm (commensurable_symm (hMapProperty2 w⁻¹)), mul_one]
  rw [hw] at s2
  rw [s2] at s1'
  have hDeltaPos : 0 < δ := relIndexRatio_pos (commensurable_symm (hMapProperty2 t))
  have d1 : δ = 1 := by nlinarith
  have hFieldProperty : IsCommensurable K₂ S := commensurable_trans (commensurable_symm (hMapProperty2 t)) exists_field_for_imaginary_conjugates
  refine ⟨hFieldProperty.1, ?_⟩
  have key : relIndexRatio K₂ S = relIndexRatio K S := by
    rw [← relIndexRatio_mul (commensurable_symm (hMapProperty2 t)) exists_field_for_imaginary_conjugates]
    show δ * _ = _
    rw [d1, one_mul]
  unfold relIndexRatio at key
  have a : (K₂.relIndex S : ℚ) ≠ 0 := by exact_mod_cast hFieldProperty.2
  have b : (K.relIndex S : ℚ) ≠ 0 := by exact_mod_cast hS
  rw [div_eq_div_iff a b] at key
  exact_mod_cast key

end PureShimura2.PadicLevelBounds

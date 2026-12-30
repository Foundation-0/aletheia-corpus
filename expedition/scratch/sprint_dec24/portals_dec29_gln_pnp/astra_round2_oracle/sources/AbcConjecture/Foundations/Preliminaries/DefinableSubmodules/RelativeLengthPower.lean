module

public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AbcFoundations
universe u

namespace PP.Sub
variable {R : Type} [CommRing R] {M : PP.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pow_le_pow {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V :=
  fun _ hx => mem_pow.2 fun i => h (mem_pow.1 hx i)

theorem pow_sum (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).oplus (pow κ U) :=
  ext_mem fun x => by simp only [mem_pow, mem_oplus, Sum.forall]

theorem comap_pow_split [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (U : M.Sub Unit) :
    (pow κ U).comap t = pow ι U := by
  refine le_antisymm (fun x hx => ?_) (map_le_iff_le_comap.1 (map_pow_le t U))
  rw [← act_one (R := R) x, ← h, act_mul]
  exact map_pow_le s U ⟨_, hx, rfl⟩
end PP.Sub

namespace PreLen
variable {R : Type} [CommRing R] (M : PreLen.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open PP PP.Sub

theorem rel_pow_equiv (e : ι ≃ κ) (U V : M.toPP.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h₁ : selectionMatrix₂ R e.symm * (selectionMatrix₂ R e.symm).transpose = 1 := selectionMatrix_mul_transpose e.symm.injective
  have h₂ : (selectionMatrix₂ R e.symm).transpose * selectionMatrix₂ R e.symm = 1 := (Matrix.mul_eq_one_comm_of_equiv e.symm).1 h₁
  rw [← map_pow h₁ U, ← map_pow h₁ V, M.rel_map_split h₂]

theorem rel_pow_pow (ι : Type) [Fintype ι] (U V : M.toPP.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [M.rel_pow_equiv e, ih, Fintype.card_congr e]
  · rw [M.rel_of_le (eq_of_isEmpty _ _).le]; simp
  · intro α _ ih
    rw [M.rel_pow_equiv (Equiv.optionEquivSumPUnit.{0} α).symm, pow_sum, pow_sum, M.rel_oplus, ih, pow_unit,
      pow_unit, Fintype.card_option, Nat.cast_succ, add_mul, one_mul]

theorem rel_sup_of_le {A C : M.toPP.Sub ι} (h : A ≤ C) (B : M.toPP.Sub ι) : M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.rel_sup_left, sup_right_comm, sup_eq_right.2 h, M.rel_sup_left']

theorem rel_sup_add_rel_inf_le (A B N : M.toPP.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have h₁ : M.rel (A ⊔ B) N ≤ M.rel B (A ⊔ N) + M.rel A N := by
    have := M.rel_triangle (A ⊔ B) (A ⊔ N) N
    rwa [M.rel_sup_of_le le_sup_left, M.rel_sup_left] at this
  have h₂ : M.rel B (A ⊔ N) + M.rel (A ⊓ B) N ≤ M.rel B N := by
    rw [← M.rel_inf B N, M.rel_add (le_sup_right : B ⊓ N ≤ A ⊓ B ⊔ B ⊓ N) (sup_le inf_le_right inf_le_left),
      M.rel_sup_left]
    exact add_le_add (M.rel_anti_right _ (sup_le_sup inf_le_left inf_le_right)) (M.rel_anti_right _ inf_le_right)
  calc _ ≤ M.rel B (A ⊔ N) + M.rel A N + M.rel (A ⊓ B) N := add_le_add h₁ le_rfl
    _ = M.rel A N + (M.rel B (A ⊔ N) + M.rel (A ⊓ B) N) := by ring
    _ ≤ _ := add_le_add le_rfl h₂

theorem rel_map_add_rel_ker_le (t : Matrix κ ι R) (A : M.toPP.Sub ι) {N : M.toPP.Sub ι} {N' : M.toPP.Sub κ}
    (h : N.map t ≤ N') : M.rel (A.map t) N' + M.rel (A ⊓ comap t ⊥) N ≤ M.rel A N := by
  rw [← M.rel_inf A N, M.rel_eq_map_add_ker t (inf_le_left : A ⊓ N ≤ A)]
  exact add_le_add (M.rel_anti_right _ ((map_mono t inf_le_right).trans h)) (M.rel_anti_right _ inf_le_right)
end PreLen

end AbcFoundations

import AbcConjecture.NumberFields.AllDegrees.ScalarExtension
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Power

open scoped ENNReal
namespace AbcNumberFields.DegreeFree
open AbcFoundations PP

section Kron
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}

omit [Fintype n] in
theorem amplify_eq_kronOne (t : Matrix κ ι R) : amplify n t = kronOne n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [amplify, kronOne, h]
  · simp [amplify, kronOne, h, Ne.symm h]

omit [Fintype n] in
theorem kronOne_eq_kronecker (t : Matrix κ ι R) :
    kronOne n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [kronOne, Matrix.kroneckerMap_apply]
  · simp [kronOne, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem kronOne_mul [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    kronOne n (s * t) = kronOne n s * kronOne n t := by
  rw [kronOne_eq_kronecker, kronOne_eq_kronecker, kronOne_eq_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [Fintype n] in
theorem kronOne_one [DecidableEq ι] : kronOne n (1 : Matrix ι ι R) = 1 := by
  rw [kronOne_eq_kronecker, Matrix.one_kronecker_one]

theorem kronOne_mul_eq_one [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R} (h : s * t = 1) :
    kronOne n s * kronOne n t = 1 := by
  rw [← kronOne_mul, h, kronOne_one]
end Kron

section Flat
variable {R : Type} [CommRing R] {M : PP R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι] [Fintype κ]

def powerBase (n : Type) [Fintype n] (U : M.Sub Unit) : (M.power n).Sub Unit := flat.symm (U.pow (Unit × n))

theorem flat_pow_powerBase (U : M.Sub Unit) : flat ((powerBase n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => mem_flat.trans <| (Sub.mem_pow (M := M.power n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (mem_flat_symm (B := U.pow (Unit × n))).trans Sub.mem_pow).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩ Sub.mem_pow.symm

theorem flat_oplus (A : (M.power n).Sub ι) (B : (M.power n).Sub κ) :
    flat (A.oplus B) = ((flat A).oplus (flat B)).comap (sel R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => mem_flat.trans <| (Sub.mem_oplus (M := M.power n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.mem_comap_selection_iff.trans Sub.mem_oplus)

omit [Fintype ι] in
theorem selection_symm_mul_selection₂ [DecidableEq ι] (e : κ ≃ ι) : sel R e.symm * sel R e = 1 := by
  rw [sel_mul_sel_eq_sel_comp, e.self_comp_symm, sel_id_eq_one]
end Flat

end AbcNumberFields.DegreeFree

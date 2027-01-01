import Erdos1183.CleanClass
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
Moment coding of words obtained by monotone rounding of a linear combination.
Equal moments imply zero scalar product of the output and input differences.
This replaces hyperplane arrangements and also works at exact ties.
-/
namespace Erdos1183.Fast
open Finset

section Linear
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def dot (w : ι → κ → ℕ) (a : κ → ℕ) (i : ι) : ℕ := ∑ j, w i j * a j

def moments (w : ι → κ → ℕ) (f : ι → ℕ) (j : κ) : ℕ := ∑ i, w i j * f i

theorem dot_swap (w : ι → κ → ℕ) (a : κ → ℕ) (f : ι → ℕ) :
    ∑ i, dot w a i * f i = ∑ j, moments w f j * a j := by
  simp only [dot, moments, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

theorem moments_determine (w : ι → κ → ℕ) (a b : κ → ℕ)
    (χ : ι → ℕ → ℕ) (hm : ∀ i, Monotone (χ i))
    (f g : ι → ℕ) (hf : ∀ i, f i = χ i (dot w a i)) (hg : ∀ i, g i = χ i (dot w b i))
    (he : moments w f = moments w g) : f = g := by
  have hor (c : κ → ℕ) :
      ∑ i, (dot w c i : ℤ) * ((f i : ℤ) - g i) = 0 := by
    simp only [mul_sub, sum_sub_distrib]
    apply sub_eq_zero.mpr
    have h : ∑ i, dot w c i * f i = ∑ i, dot w c i * g i := by
      rw [dot_swap, dot_swap, he]
    exact_mod_cast h
  have hp (i : ι) (_ : i ∈ (univ : Finset ι)) :
      0 ≤ ((dot w a i : ℤ) - dot w b i) * ((f i : ℤ) - g i) := by
    rw [hf, hg]
    rcases le_total (dot w a i) (dot w b i) with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Int.ofNat_le.mpr h)) (sub_nonpos.mpr (Int.ofNat_le.mpr (hm i h)))
    · exact mul_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr h))
        (sub_nonneg.mpr (Int.ofNat_le.mpr (hm i h)))
  have hzero : ∑ i, ((dot w a i : ℤ) - dot w b i) * ((f i : ℤ) - g i) = 0 := by
    simp only [sub_mul, sum_sub_distrib, hor, sub_self]
  funext i
  rcases mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hp).mp hzero i (mem_univ i)) with h|h
  · have h' : dot w a i = dot w b i := Int.ofNat_inj.mp (sub_eq_zero.mp h)
    rw [hf, hg, h']
  · exact Int.ofNat_inj.mp (sub_eq_zero.mp h)

end Linear

def monomials (s k : ℕ) (i : Fin s) (j : Fin k) := i.val^j.val

def floorWord (s k D : ℕ) (a : Fin k → ℕ) (i : Fin s) :=
  dot (monomials s k) (fun j => a j % D) i / D

def coordBudget (s k : ℕ) := s*(s^k*(k*s^k)) + 1

def wordBudget (s k : ℕ) := (coordBudget s k)^k

theorem monomial_le {s k : ℕ} (i : Fin s) (j : Fin k) :
    monomials s k i j ≤ s^k :=
  (Nat.pow_le_pow_left i.isLt.le _).trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt i.isLt) j.isLt.le)

theorem floorWord_le {s k D : ℕ} (a : Fin k → ℕ) (i : Fin s) :
    floorWord s k D a i ≤ k*s^k := by
  by_cases hd : D = 0
  · simp [floorWord, hd]
  apply Nat.div_le_of_le_mul
  calc
    _ ≤ ∑ _ : Fin k, s^k*D := by
      apply sum_le_sum
      exact fun j _ => Nat.mul_le_mul (monomial_le i j) (Nat.mod_lt _ (Nat.pos_of_ne_zero hd)).le
    _ = D * (k*s^k) := by simp; ring

def momentTag (s k D : ℕ) (a : Fin k → ℕ) : Fin k → Fin (coordBudget s k) :=
  fun j => ⟨moments (monomials s k) (floorWord s k D a) j, by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ _ : Fin s, (s^k)*(k*s^k) := by
        apply sum_le_sum
        exact fun i _ => Nat.mul_le_mul (monomial_le i j) (floorWord_le a i)
      _ = _ := by simp⟩

theorem floorWord_unique {s k D : ℕ} {a b : Fin k → ℕ}
    (h : momentTag s k D a = momentTag s k D b) :
    floorWord s k D a = floorWord s k D b := by
  refine moments_determine (monomials s k) (fun j => a j % D) (fun j => b j % D)
    (fun _ n => n / D) (fun _ _ _ h => Nat.div_le_div_right h) _ _
    (fun _ => rfl) (fun _ => rfl) ?_
  funext j
  exact congrArg Fin.val (congrFun h j)

theorem momentTag_card (s k : ℕ) :
    Fintype.card (Fin k → Fin (coordBudget s k)) = wordBudget s k := by
  simp [wordBudget]

end Erdos1183.Fast

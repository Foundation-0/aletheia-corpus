module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size

@[expose] public section

namespace AbcFoundations.Diagonal.ExponentCounting₂
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
noncomputable section
variable {G C : Type} [Fintype G] [Fintype C] {r D : ℕ} {H : ℕ → ℕ}

def psum (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) : ℕ := ∑ g, ∑ c with vr c ≤ j, n g c

def ExponentWindows (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : Prop := ∀ j,
  psum vr (fun (_ : G) _ => D) j < H 0 + psum vr n j ∧ H 0 + psum vr n j ≤ H j + psum vr (fun (_ : G) _ => D) j

def weight (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) : ℤ :=
  if ExponentWindows H D vr n then 2 ^ (psum vr (fun (_ : G) _ => D) (.last r) - psum vr n (.last r)) else 0

lemma psum_le (vr : C → Fin r) {n : G → C → ℕ} {m : ℕ} (h : ∀ g c, n g c ≤ m) (j : Fin r) :
    psum vr n j ≤ card G * (card C * m) :=
  sum_le_card_nsmul _ _ _ fun g _ => (sum_le_card_nsmul _ _ m fun c _ => h g c).trans
    (Nat.mul_le_mul_right m (card_le_univ _))

def expo (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : ExponentVector :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma sum_exponent_range (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), expo h D vr n k = h + psum vr n j - psum vr (fun (_ : G) _ => D) j := by
  have one : ∀ (i : ℕ) (a : ℤ), ∑ k ∈ range (j + 1), Finsupp.single i a k = if i ≤ j then a else 0 :=
    fun i a => by simp [Finsupp.single_apply]
  simp only [expo, Finsupp.add_apply, sum_add_distrib, Finsupp.finsetSum_apply]
  rw [one, ite_eq_left (Nat.zero_le _), sum_comm, add_sub_assoc]
  congr 1
  simp only [psum, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm, sum_filter]
  exact sum_congr rfl fun c _ => by rw [one]; rfl

lemma tot_expo_eq_add_psum_sub_psum (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    tot (expo h D vr n) = h + psum vr n (.last r) - psum vr (fun (_ : G) _ => D) (.last r) := by
  rw [← sum_exponent_range, tot]
  refine Finsupp.sum_of_support_subset _ (fun k hk => ?_) _ fun _ _ => rfl
  by_contra hk'
  have hk0 : r + 1 ≤ k := by simpa using hk'
  have : ∀ c, (vr c : ℕ) ≠ k := fun c => ((vr c).2.trans_le hk0).ne
  have h0 : 0 ≠ k := by omega
  simp [expo, this, h0] at hk

lemma inTruncationWindow_expo_iff (vr : C → Fin r) (n : G → C → ℕ) : InTruncationWindow H r (expo (H 0) D vr n) ↔ ExponentWindows H D vr n := by
  refine ⟨fun h j => ?_, fun h j hj => ?_⟩
  · have := h j j.2
    rw [sum_exponent_range] at this; omega
  · have := h ⟨j, hj⟩
    have e := sum_exponent_range (D := D) (H 0) vr n ⟨j, hj⟩
    simp only at this e
    rw [e]; omega

lemma prod_single {X : Type} (S : Finset X) (e : X → ExponentVector) (z : X → ℤ) :
    ∏ x ∈ S, (AddMonoidAlgebra.single (e x) (z x) : WeightRing) = AddMonoidAlgebra.single (∑ x ∈ S, e x) (∏ x ∈ S, z x) := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [prod_insert ha, sum_insert ha, prod_insert ha, ih, AddMonoidAlgebra.single_mul_single]

lemma kept_term (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * kept H (r + 1) (xp (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * weight H D vr n : ℤ) : ℚ) := by
  simp only [prod_single, xp, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [kept, keptValueOn_single]
  change _ * (if InTruncationWindow H (r + 1) (expo (H 0) D vr n) then _ * (2 : ℚ) ^ (-tot (expo (H 0) D vr n)) else 0) = _
  rw [inTruncationWindow_expo_iff, weight, tot_expo_eq_add_psum_sub_psum]
  split_ifs with hw
  · have := (hw (.last r)).2
    rw [Fin.val_last, hH] at this
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_le_add_left this)
    rw [hq, Nat.add_sub_cancel_left, mul_left_comm, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    push_cast
    rw [← zpow_natCast]
    congr 2; ring
  · simp

end
end AbcFoundations.Diagonal.ExponentCounting₂

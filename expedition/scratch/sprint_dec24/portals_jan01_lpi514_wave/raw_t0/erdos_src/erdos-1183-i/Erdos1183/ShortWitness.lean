import Erdos1183.Mixing
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.GCD.BigOperators

/-! Short nonzero signed witnesses. The loss at sites not determined by
the witness is paid by divisibility of that same witness. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}


def radix (p : Fin m → ℕ) := ∏ i, p i
def cofactor (p : Fin m → ℕ) (i : Fin m) := ∏ j ∈ univ.erase i, p j

theorem cofactor_mul (p : Fin m → ℕ) (i : Fin m) :
    cofactor p i * p i = radix p := prod_erase_mul _ _ (mem_univ _)

theorem cofactor_dvd (p : Fin m → ℕ) {i j : Fin m} (h : i ≠ j) :
    p i ∣ cofactor p j := dvd_prod_of_mem _ (mem_erase.mpr ⟨h,mem_univ _⟩)

theorem cofactor_coprime (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (i : Fin m) : (cofactor p i).Coprime (p i) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro j hj
  exact (Nat.coprime_primes (hp j) (hp i)).mpr (hinj.ne (mem_erase.mp hj).1)

theorem distinct_dvd (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (s : Finset (Fin m)) {n : ℕ} (h : ∀ i ∈ s, p i ∣ n) :
    (∏ i ∈ s, p i) ∣ n := by
  rw [← prod_image (f := fun k => k) hinj.injOn]
  apply prod_primes_dvd
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact Nat.prime_iff.mp (hp i)
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact h i hi

theorem free_count (s : Finset (Fin m)) (F : Choice p → Prop)
    (h : ∀ a b, F a → F b → ∀ i ∉ s, a i = b i) :
    (univ.filter F).card ≤ ∏ i ∈ s, p i := by
  let g (b : Choice p) := fun i : s => b i
  have hi : Set.InjOn g ↑(univ.filter F) := by
    intro a ha b hb he
    funext i
    by_cases hs : i ∈ s
    · exact congrFun he ⟨i,hs⟩
    · exact h a b (mem_filter.mp ha).2 (mem_filter.mp hb).2 i hs
  calc
    _ ≤ (univ : Finset (∀ i : s, Fin (p i-1))).card :=
      card_le_card_of_injOn g (fun _ _ => mem_univ _) hi
    _ = ∏ i ∈ s, (p i - 1) := by
      rw [card_univ,Fintype.card_pi]
      simp only [Fintype.card_fin]
      exact prod_attach s (fun i => p i-1)
    _ ≤ _ := prod_le_prod fun i _ => Nat.sub_le _ _

theorem short_witness (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (s : Finset (Fin m)) (F : Choice p → ℤ → Prop) (T : ℕ)
    (hd : ∀ b z, F b z → ∀ i ∈ s, p i ∣ z.natAbs)
    (he : ∀ a b z, F a z → F b z → ∀ i ∉ s, a i = b i) :
    (univ.filter (fun b => ∃ z, z ≠ 0 ∧ z.natAbs ≤ T ∧ F b z)).card ≤ 2*T := by
  let d := ∏ i ∈ s, p i
  let B (k : ℕ) := (univ.filter fun b => F b k) ∪ (univ.filter fun b => F b (-(k:ℤ)))
  have hc : ∀ k, (B k).card ≤ d+d := by
    intro k
    exact (card_union_le _ _).trans (Nat.add_le_add
      (free_count s (fun b => F b k) (fun a b => he a b _))
      (free_count s (fun b => F b (-(k:ℤ))) (fun a b => he a b _)))
  calc
    _ ≤ ((Icc 1 (T/d)).biUnion fun k => B (k*d)).card := by
      apply card_le_card
      intro b hb
      obtain ⟨z,hz,hl,hf⟩ := (mem_filter.mp hb).2
      have hdz : d ∣ z.natAbs := distinct_dvd hp hinj s (hd b z hf)
      have eq := Nat.div_mul_cancel hdz
      apply mem_biUnion.mpr
      refine ⟨z.natAbs/d,mem_Icc.mpr ⟨?_,Nat.div_le_div_right hl⟩,?_⟩
      · have hn : z.natAbs/d ≠ 0 := by
          intro h
          rw [h,zero_mul] at eq
          exact Int.natAbs_ne_zero.mpr hz eq.symm
        exact Nat.one_le_iff_ne_zero.mpr hn
      · rw [eq]
        rcases Int.natAbs_eq_iff.mp (rfl : z.natAbs = z.natAbs) with h|h
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h ▸ hf⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h ▸ hf⟩)
    _ ≤ (Icc 1 (T/d)).card * (d+d) :=
      card_biUnion_le_card_mul _ _ _ (fun k _ => hc _)
    _ ≤ _ := by
      rw [Nat.card_Icc, Nat.add_sub_cancel,mul_add]
      have := Nat.div_mul_le_self T d
      omega

end
end Erdos1183.Slot

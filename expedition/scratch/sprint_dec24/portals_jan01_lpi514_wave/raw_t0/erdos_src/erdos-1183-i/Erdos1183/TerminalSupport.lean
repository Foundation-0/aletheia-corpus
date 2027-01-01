import Erdos1183.TerminalDissociated

/-! Cardinality of a product with a bounded dissociated transversal.
Adding the transversal's full weight once per unused factor replaces
signed coefficients by natural numbers in [0,2r]. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]
variable {X Y U V J : Finset α} {wt f : α → ℕ} {A : α → Finset ℕ}
variable {u z b p K D : ℕ} {S : Finset ℕ}

theorem sums_union_card (A : α → Finset ℕ) (hd : Disjoint X Y) :
    (sums A (X ∪ Y)).card ≤ (sums A X).card * (sums A Y).card := by
  let R := (sums A X) ×ˢ (sums A Y)
  have hs : sums A (X ∪ Y) ⊆ R.image (fun p => p.1+p.2) := by
    intro z hz
    obtain ⟨f,hf,rfl⟩ := mem_sums.mp hz
    refine mem_image.mpr ⟨(weight f X,weight f Y),mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact mem_sums.mpr ⟨f,fun x hx => hf x (mem_union_left _ hx),rfl⟩
    · exact mem_sums.mpr ⟨f,fun x hx => hf x (mem_union_right _ hx),rfl⟩
    · exact (sum_union hd).symm
  exact (card_le_card hs).trans (card_image_le.trans (by rw [card_product]))

theorem sums_card_pow (h : ∀ x ∈ X, (A x).card ≤ K) :
    (sums A X).card ≤ K^X.card := by
  induction X using Finset.induction_on with
  | empty =>
    have hs : sums A ∅ ⊆ {0} := by
      intro z hz
      obtain ⟨f,-,rfl⟩ := mem_sums.mp hz
      simp [weight]
    simpa using card_le_card hs
  | @insert x X hx ih =>
    have hs : sums A {x} ⊆ A x := by
      intro z hz
      obtain ⟨f,hf,rfl⟩ := mem_sums.mp hz
      simpa [weight] using hf x (mem_singleton_self _)
    have hd : Disjoint X {x} := disjoint_singleton_right.mpr hx
    rw [card_insert_of_notMem hx,Nat.pow_succ,← union_singleton]
    exact (sums_union_card A hd).trans (Nat.mul_le_mul
      (ih fun _ hm => h _ (mem_insert_of_mem hm))
      ((card_le_card hs).trans (h _ (mem_insert_self _ _))))

def mask (U : Finset α) (x : α) : ℕ := if x ∈ U then 1 else 0

theorem mask_bound (U : Finset α) (x : α) : mask U x ≤ 1 := by
  unfold mask
  split <;> omega

theorem mask_weight (wt : α → ℕ) (hu : U ⊆ J) :
    ∑ x ∈ J, mask U x * wt x = weight wt U := by
  rw [weight]
  simp only [mask,ite_mul,one_mul,zero_mul,← sum_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr hu]

theorem translated_coefficient (hu : U ⊆ J) (hv : V ⊆ J)
    (heq : u + weight wt U = weight wt V) :
    ∃ c : α → ℕ, (∀ x, c x ≤ 2) ∧
      u + weight wt J = ∑ x ∈ J, c x * wt x := by
  refine ⟨fun x => mask V x + mask (J \ U) x,
    fun x => Nat.add_le_add (mask_bound _ _) (mask_bound _ _),?_⟩
  simp only [Nat.add_mul,sum_add_distrib]
  rw [mask_weight wt hv,mask_weight wt sdiff_subset]
  have h : weight wt (J \ U) + weight wt U = weight wt J := by
    rw [weight,weight,weight,← sum_union sdiff_disjoint,sdiff_union_of_subset hu]
  omega

def spanEntries (wt : α → ℕ) (r : ℕ) (x : α) : Finset ℕ :=
  (range (2*r+1)).image fun j => j*wt x

theorem Represented.shift (hr : Represented A wt J Y) (hz : z ∈ sums A Y) :
    z + Y.card * weight wt J ∈ sums (spanEntries wt Y.card) J := by
  obtain ⟨f,hf,rfl⟩ := mem_sums.mp hz
  have hco : ∀ y ∈ Y, ∃ c : α → ℕ, (∀ x, c x ≤ 2) ∧
      f y + weight wt J = ∑ x ∈ J, c x * wt x := by
    intro y hy
    obtain ⟨U,hu,V,hv,heq⟩ := hr _ hy _ (hf _ hy)
    exact translated_coefficient hu hv heq
  choose! c hc hcf using hco
  let g := fun x => (∑ y ∈ Y, c y x) * wt x
  refine mem_sums.mpr ⟨g,?_,?_⟩
  · intro x _
    have hl : ∑ y ∈ Y, c y x ≤ 2*Y.card := by
      calc
        _ ≤ ∑ _y ∈ Y, 2 := sum_le_sum fun y hy => hc y hy x
        _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
    exact mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hl),rfl⟩
  · calc
      weight g J = ∑ x ∈ J, ∑ y ∈ Y, c y x * wt x := by
        simp only [weight,g,sum_mul]
      _ = ∑ y ∈ Y, ∑ x ∈ J, c y x * wt x := sum_comm
      _ = ∑ y ∈ Y, (f y + weight wt J) := (sum_congr rfl hcf).symm
      _ = weight f Y + Y.card * weight wt J := by
        rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul]
        rfl

theorem Represented.card (hr : Represented A wt J Y) :
    (sums A Y).card ≤ (2*Y.card+1)^J.card := by
  calc
    _ ≤ (sums (spanEntries wt Y.card) J).card :=
      card_le_card_of_injOn (fun z => z + Y.card * weight wt J)
        (fun _ hz => hr.shift hz) (fun _ _ _ _ h => Nat.add_right_cancel h)
    _ ≤ _ := sums_card_pow fun _ _ => card_image_le.trans (by rw [card_range])

theorem cube_support (h : Normalized A X) (hk : 0 < K) (hcard : ∀ x ∈ X, (A x).card ≤ K)
    (hc : CubeFree S p) (hs : ∀ z ∈ sums A X, b+z ∈ S) :
    (sums A X).card ≤ K^p * (2*X.card+1)^p := by
  obtain ⟨J,hj,wt,hp,hr⟩ := small_transversal h hc hs
  have hl : (X \ J).card ≤ X.card := card_le_card sdiff_subset
  have hr' := sums_union_card A (show Disjoint J (X \ J) from disjoint_sdiff)
  rw [union_sdiff_of_subset hj] at hr'
  apply hr'.trans
  apply Nat.mul_le_mul
  · exact (sums_card_pow (fun _ hx => hcard _ (hj hx))).trans (Nat.pow_le_pow_right hk hp.le)
  · exact hr.card.trans ((Nat.pow_le_pow_left (by omega : 2*(X \ J).card+1 ≤ 2*X.card+1)
      J.card).trans (Nat.pow_le_pow_right (by omega) hp.le))

end Erdos1183.Terminal

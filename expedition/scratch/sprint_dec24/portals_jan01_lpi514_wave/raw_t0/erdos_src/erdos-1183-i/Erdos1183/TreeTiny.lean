import Erdos1183.TreePack

/-! Exact packing of longer-step subprogressions in a tiny-step row.
Both lengths are numbers of gaps. The cap word and the step multiplier
may be selected separately at each original step. -/

namespace Erdos1183.Tree.Many
open Finset Terminal
open scoped Classical BigOperators

variable {a d h k m l e x : ℕ} {r s : ℕ × ℕ} {X Y : Finset ℕ}

def batches (h k m : ℕ) :=
  range m ×ˢ range ((h+1)/(m*(k+1)))

def start (a d k m : ℕ) (r : ℕ × ℕ) := a + (r.1 + m*(r.2*(k+1)))*d

def subrow (a d k m : ℕ) (r : ℕ × ℕ) := row (start a d k m r) (m*d) k

theorem batches_card : (batches h k m).card = m*((h+1)/(m*(k+1))) := by
  simp [batches]

theorem subrow_index (hx : x ∈ subrow a d k m r) :
    ∃ j < k+1, a+(r.1+m*(r.2*(k+1)+j))*d = x := by
  obtain ⟨j,hj,rfl⟩ := mem_row.mp hx
  exact ⟨j,Nat.lt_succ_of_le hj,by unfold start;ring⟩

theorem subrow_subset (hr : r ∈ batches h k m) :
    subrow a d k m r ⊆ row a d h := by
  obtain ⟨hr,ht⟩ := mem_product.mp hr
  rw [mem_range] at hr ht
  intro x hx
  obtain ⟨j,hj,rfl⟩ := subrow_index hx
  refine mem_row.mpr ⟨_,?_,rfl⟩
  have hh : (r.2+1)*(m*(k+1)) ≤ h+1 :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (Nat.succ_pos k))).mp ht
  have hu : m*(r.2*(k+1)+j+1) ≤ h+1 := by
    rw [Nat.add_assoc]
    exact (Nat.mul_le_mul_left m (Nat.add_le_add_left hj (r.2*(k+1)))).trans
      (by rw [← Nat.succ_mul,Nat.mul_left_comm];exact hh)
  rw [Nat.mul_succ] at hu
  omega

theorem disjoint_subrows (hd : 0 < d) :
    (batches h k m : Set (ℕ × ℕ)).PairwiseDisjoint (subrow a d k m) := by
  intro r hr s hs hne
  apply disjoint_left.mpr
  intro x hx hx'
  have hr' := mem_range.mp (mem_product.mp hr).1
  have hs' := mem_range.mp (mem_product.mp hs).1
  have hm : 0 < m := by omega
  obtain ⟨i,hi,rfl⟩ := subrow_index hx
  obtain ⟨j,hj,he⟩ := subrow_index hx'
  have he' := Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  have h₁ : s.1 = r.1 := by
    simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr',Nat.mod_eq_of_lt hs']
      using congrArg (· % m) he'
  rw [h₁] at he'
  have h₂ := Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel he')
  have h₃ : j = i := by
    simpa only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
      using congrArg (· % (k+1)) h₂
  rw [h₃] at h₂
  exact hne (Prod.ext h₁.symm (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
    (Nat.add_right_cancel h₂)).symm)


theorem edits (hd : 0 < d)
    (hc : ∀ v, row v (m*d) k ⊆ row a d h → ¬ row v (m*d) k ⊆ Y) :
    m*((h+1)/(m*(k+1))) ≤ (row a d h \ Y).card := by
  have ha (r : ℕ × ℕ) (hr : r ∈ batches h k m) :
      ∃ x ∈ subrow a d k m r, x ∉ Y :=
    not_subset.mp (hc _ (subrow_subset hr))
  choose! f hf using ha
  rw [← batches_card]
  apply card_le_card_of_injOn f
  · exact fun r hr => mem_sdiff.mpr ⟨subrow_subset hr (hf r hr).1,(hf r hr).2⟩
  · intro r hr s hs he
    by_contra hne
    exact disjoint_left.mp (disjoint_subrows (a := a) hd hr hs hne)
      (hf r hr).1 (he.symm ▸ (hf s hs).1)

theorem edits_half (hd : 0 < d) (hm : 0 < m) (hh : m*(k+1) ≤ h+1)
    (hc : ∀ v, row v (m*d) k ⊆ row a d h → ¬ row v (m*d) k ⊆ Y) :
    h+1 ≤ 2*(k+1)*(row a d h \ Y).card := by
  have hp : 0 < m*(k+1) := Nat.mul_pos hm (Nat.succ_pos k)
  have hr := Nat.mod_lt (h+1) hp
  have hu := Nat.mod_add_div (h+1) (m*(k+1))
  have ht : 1 ≤ (h+1)/(m*(k+1)) :=
    (Nat.le_div_iff_mul_le hp).mpr (by simpa only [Nat.one_mul] using hh)
  have hl := Nat.le_mul_of_pos_right (m*(k+1)) ht
  refine le_trans ?_ (Nat.mul_le_mul_left _ (edits hd hc))
  rw [← Nat.mul_assoc,Nat.mul_assoc 2,Nat.mul_comm (k+1) m,Nat.mul_assoc]
  omega

theorem SmallFree.mono (ht : SmallFree X h e) (hh : h ≤ l) : SmallFree X l e := by
  intro d hd a ha
  apply ht d hd a
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_row.mp hx
  exact ha (mem_row.mpr ⟨_,hj.trans hh,rfl⟩)

theorem SmallFree.from_edits
    (old : ℕ → Finset ℕ) (m k : ℕ → ℕ)
    (hc : ∀ d, 0 < d → d < e → ∀ a, row a d h ⊆ X →
       ∀ v, row v (m d*d) (k d) ⊆ row a d h → ¬ row v (m d*d) (k d) ⊆ old d)
    (hz : ∀ d, 0 < d → d < e → ∀ a, row a d h ⊆ X →
       (row a d h \ old d).card < m d*((h+1)/(m d*(k d+1)))) :
    SmallFree X h e := by
  intro d hd a ha
  by_contra! he
  exact (hz d hd he a ha).not_ge (edits hd (hc d hd he a ha))

end Erdos1183.Tree.Many




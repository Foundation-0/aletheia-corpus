import Erdos1183.TerminalExternal

/-! Summation for independent incoming targets. The entry ranges
cover the entire local extension. Only the uppermost bounded number
of occupied incoming scales pay the linear light term. -/

namespace Erdos1183.Terminal.Run
open Finset
open scoped Classical

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {J : Tree.Extension α}
variable {u v H M L h p g q s d a k err n : ℕ} {S : Finset ℕ}
variable {W : Finset (Finset β)} {fee : ℕ → ℕ}

noncomputable def entries (J : Tree.Extension α) (wt : α → ℕ) (H M s : ℕ) :=
  univ.filter fun x => index J wt H M (J.entry x) = s

theorem Batch.entries (hb : Batch J wt H M s u v) :
    light J u v ⊆ Run.entries J wt H M s := by
  intro x hx
  obtain ⟨hu,hv⟩ := light_entry hb.bound hx
  have h₁ := index_mono J wt H M hu.le
  have h₂ := index_mono J wt H M hv
  have h₃ := hb.same
  have h₄ := hb.label
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

omit [PartialOrder β] [Fintype β] in
theorem batch_total (hn : ∀ t, index J wt H M t < n)
    (hp : ∀ s < n, ∀ u v, Batch J wt H M s u v →
      (bundle (allAt J wt H M s) W).card ≤ fee s + err + k*weight wt (light J u v)) :
    W.card * (ideals α).card ≤ (∑ s ∈ range n, fee s) + n*err + k*weight wt univ := by
  have h₁ : ∑ s ∈ range n, (allAt J wt H M s).card = (ideals α).card := by
    have he := sum_fiberwise_of_maps_to (s := ideals α) (t := range n)
      (g := fun I : Finset α => index J wt H M I.card)
      (fun _ _ => mem_range.mpr (hn _)) (fun _ => (1:ℕ))
    simpa [allAt] using he
  have h₂ : ∑ s ∈ range n, weight wt (entries J wt H M s) = weight wt univ :=
    sum_fiberwise_of_maps_to (g := fun x => index J wt H M (J.entry x))
      (fun _ _ => mem_range.mpr (hn _)) wt
  rw [← h₁,← h₂,mul_sum,mul_sum,show n*err = ∑ _s ∈ range n, err by simp,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum ?_
  intro s hs
  rcases (allAt J wt H M s).eq_empty_or_nonempty with he | he
  · rw [he,card_empty,mul_zero]
    exact Nat.zero_le _
  obtain ⟨u,v,hb⟩ := batch he
  rw [← bundle_card]
  exact (hp _ (mem_range.mp hs) _ _ hb).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (weight_mono _ hb.entries)) _)

variable {R : Cuts} {i : ℕ} {A : ℕ → Finset (Finset β)}
variable {pay : ℕ → ℕ → ℕ} {loss : ℕ → ℕ}

def Exposed (R : Cuts) (A : ℕ → Finset (Finset β)) (i : ℕ) :=
  i ∈ R.bands ∧ (A i).Nonempty ∧ ∀ j ∈ R.bands, (A j).Nonempty → j ≤ i+R.gap

noncomputable def topBands (R : Cuts) (A : ℕ → Finset (Finset β)) :=
  R.bands.filter (Exposed R A)

omit [PartialOrder α] [Fintype α] [DecidableEq α] [PartialOrder β] [Fintype β] [DecidableEq β] in
theorem topBands_bound (R : Cuts) (A : ℕ → Finset (Finset β)) :
    (topBands R A).card ≤ R.gap+1 := by
  rcases (topBands R A).eq_empty_or_nonempty with he | hn
  · simp [he]
  obtain ⟨i,hi,hmin⟩ := exists_min_image _ id hn
  have hh := (mem_filter.mp hi).2
  rw [← card_range (R.gap+1)]
  refine card_le_card_of_injOn (fun j => j-i) ?_ ?_
  · intro j hj
    have hj := (mem_filter.mp hj).2
    have he := hh.2.2 j hj.1 hj.2.1
    change j-i ∈ range (R.gap+1)
    exact mem_range.mpr (by omega)
  · intro j hj l hl he
    have h1 : i ≤ j := hmin _ hj
    have h2 : i ≤ l := hmin _ hl
    change j-i = l-i at he
    omega

omit [PartialOrder β] [Fintype β] in
theorem external_total (hcov : W ⊆ R.bands.biUnion A)
    (hp : ∀ i ∈ R.bands, (A i).Nonempty → ∀ s < R.size (weight wt univ) i,
      ∀ u v, Batch J wt (R.H i) (R.M i) s u v →
      (bundle (allAt J wt (R.H i) (R.M i) s) (A i)).card ≤
        pay i s + loss i + (if Exposed R A i then k else 0)*weight wt (light J u v)) :
    W.card * (ideals α).card ≤
      (∑ i ∈ R.bands, ∑ s ∈ range (R.size (weight wt univ) i), pay i s) +
      (∑ i ∈ R.bands, R.size (weight wt univ) i*loss i) +
      (R.gap+1)*(k*weight wt univ) := by
  have hc := Nat.mul_le_mul_right (ideals α).card ((card_le_card hcov).trans card_biUnion_le)
  rw [sum_mul] at hc
  have hsum : (∑ i ∈ R.bands, (if Exposed R A i then k else 0)*weight wt univ)
      ≤ (R.gap+1)*(k*weight wt univ) := by
    simp_rw [ite_mul,zero_mul]
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (topBands_bound R A)
  refine hc.trans (le_trans ?_ (Nat.add_le_add_left hsum _))
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum ?_
  intro i hi
  rcases (A i).eq_empty_or_nonempty with he | hn
  · rw [he,card_empty,zero_mul]
    exact Nat.zero_le _
  exact batch_total (fun t => Nat.lt_succ_of_le (index_bound J wt (R.order i hi) t))
    (hp i hi hn)

end Erdos1183.Terminal.Run

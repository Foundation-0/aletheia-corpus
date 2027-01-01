import Erdos1183.TerminalRecursion

/-! Finite LOCAL bound with an explicit loss and an actual-Boolean
extraction. The source form only requires progression caps inside
one incompatible trace. -/

namespace Erdos1183.Terminal

open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {S : Finset ℕ}
variable {d Q h g A T b p z : ℕ}
variable {B U I H W Z : Finset α} {F : Finset (Finset α)} {x : α}

def incompatible (wt : α → ℕ) (d Q h : ℕ) : Finset α :=
  univ.filter fun x => ¬(d ∣ Q*wt x ∧ Q*(Q*wt x) ≤ h*d)

omit [PartialOrder α] [DecidableEq α] in
@[simp] theorem mem_incompatible :
    x ∈ incompatible wt d Q h ↔ ¬(d ∣ Q*wt x ∧ Q*(Q*wt x) ≤ h*d) := by
  simp [incompatible]

omit [PartialOrder α] [DecidableEq α] in
theorem incompatible_ne (hh : Q*Q ≤ h) (hx : x ∈ incompatible wt d Q h) : wt x ≠ d := by
  intro he
  apply mem_incompatible.mp hx
  rw [he,← Nat.mul_assoc]
  exact ⟨dvd_mul_left _ _,Nat.mul_le_mul_right _ hh⟩

noncomputable def source (wt : α → ℕ) (d Q h : ℕ) (Z : Finset α) : Finset (Finset α) :=
  fibre (ideals α) (incompatible wt d Q h) Z

@[simp] theorem mem_source :
    I ∈ source wt d Q h Z ↔ IsIdeal I ∧ incompatible wt d Q h ∩ I = Z := by
  simp [source]

theorem source_box (hn : (source wt d Q h Z).Nonempty) :
    ∃ B U, Valid B U ∧ Compatible wt B U d Q h ∧ box B U = source wt d Q h Z := by
  let E := source wt d Q h Z
  let W := incompatible wt d Q h
  have hall : Valid (∅ : Finset α) univ := by
    refine ⟨?_,fun _ _ _ _ => mem_univ _,empty_subset _⟩
    intro x y _ hy
    exact (notMem_empty y hy).elim
  have hv : Varies E (univ \ ∅) := fun _ _ _ _ x _ _ => by simp
  obtain ⟨B,U,hb,-,-,-,hB,hU,hs,-,-⟩ := trace_window hall hv hn
    (fun _ h => (mem_source.mp h).1) (W := W) (by simp)
    (fun _ h => (mem_source.mp h).2)
  refine ⟨B,U,hb,?_,Subset.antisymm ?_ ?_⟩
  · intro x hx
    by_contra hm
    have hxw : x ∈ W := mem_incompatible.mpr hm
    have hu := mem_inter.mpr ⟨hxw,(mem_sdiff.mp hx).1⟩
    rw [hU,← hB] at hu
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hu).2
  · intro I hi
    obtain ⟨hi,hl,hu⟩ := mem_box.mp hi
    refine mem_source.mpr ⟨hi,Subset.antisymm ?_ ?_⟩
    · rw [← hU]
      exact inter_subset_inter (Subset.refl _) hu
    · rw [← hB]
      exact inter_subset_inter (Subset.refl _) hl
  · intro I hi
    simpa [clampIdeal] using hs I hi

theorem Peaks.source_movable (hp : Peaks wt d I H) (hh : Q*Q ≤ h)
    (hb : box B U = source wt d Q h Z) (hi : I ∈ source wt d Q h Z) :
    H ⊆ U \ B := by
  have hbox : I ∈ box B U := hb.symm ▸ hi
  have hdel : I \ H ∈ box B U := by
    rw [hb]
    refine mem_source.mpr ⟨hp.remove,?_⟩
    have heq := (mem_source.mp hi).2
    rw [← heq]
    ext x
    simp only [mem_inter,mem_sdiff]
    refine ⟨fun h => ⟨h.1,h.2.1⟩,?_⟩
    exact fun h => ⟨h.1,h.2,fun hx => incompatible_ne hh h.1 (hp.equal x hx)⟩
  intro x hx
  exact mem_sdiff.mpr ⟨(mem_box.mp hbox).2.2 (hp.sub hx),
    fun h => (mem_sdiff.mp ((mem_box.mp hdel).2.1 h)).2 hx⟩

theorem source_witness (hr : Rules wt S d Q h g A T)
    (hh : Q*Q ≤ h) (hneed : initialNeed Q T h ≤ 2*b)
    (hs : ∀ I ∈ source wt d Q h Z, weight wt I ∈ S)
    (hf : ∀ I ∈ F, Rich wt d (2*b) I)
    (ht : ∀ I ∈ F, incompatible wt d Q h ∩ I = Z) (hn : F.Nonempty) :
    Witness wt d Q A T (localCost Q g T) F := by
  have hsrc : F ⊆ source wt d Q h Z := by
    intro I hi
    obtain ⟨_,hp,-⟩ := hf I hi
    exact mem_source.mpr ⟨hp.ideal,ht I hi⟩
  obtain ⟨B,U,hb,hc,heq⟩ := source_box (hn.mono hsrc)
  have hbox : F ⊆ box B U := heq.symm ▸ hsrc
  refine local_witness hr hb hc (by rw [heq]; exact hs) ?_ ?_ hn
  · intro I hi J hj x hx hx'
    exact mem_sdiff.mpr ⟨(mem_box.mp (hbox hi)).2.2 hx,
      fun hb => hx' ((mem_box.mp (hbox hj)).2.1 hb)⟩
  · intro I hi
    obtain ⟨H,hp,hh'⟩ := hf I hi
    exact ⟨H,hp,hp.source_movable hh heq (hsrc hi),hneed.trans hh'⟩

/-- Incompatible-item bound supplied by the antichain geometry. -/
def AntichainBound (wt : α → ℕ) (d Q h b p : ℕ) : Prop :=
  ∀ H, Flat wt d H → b ≤ H.card →
    ∀ Y ⊆ incompatible wt d Q h, Anti Y → Apart H Y → Y.card ≤ p

def totalCost (Q g T p : ℕ) : ℕ := (g+1)*(16*g*(p+1)) + localCost Q g T

theorem projected_witness (hr : Rules wt S d Q h g A T)
    (hh : Q*Q ≤ h) (hneed : initialNeed Q T h ≤ 2*b)
    (hs : ∀ I, IsIdeal I → weight wt I ∈ S)
    (ha : AntichainBound wt d Q h b p)
    (hf : ∀ I ∈ F, Rich wt d (2*b) I) (hn : F.Nonempty) :
    Witness wt d Q A T (totalCost Q g T p) F := by
  let W := incompatible wt d Q h
  have hcard : (traces F W).card ≤ 2^((g+1)*(16*g*(p+1))) :=
    incompatible_count hr.gpos hr.big (fun _ hx => incompatible_ne hh hx) hf ha
  obtain ⟨Z,_,hn',hm⟩ := traces_branch W hn
  have he : fibre F W Z ⊆ F := filter_subset _ _
  have hw := source_witness (Z := Z) hr hh hneed
    (fun I hi => hs I (mem_source.mp hi).1) (fun I hi => hf I (he hi))
    (fun I hi => (mem_fibre.mp hi).2) hn'
  exact hw.lift he (hm.trans (Nat.mul_le_mul_right _ hcard)) le_rfl


/-- The count and the large-Boolean covering assertion with loss r.
A is a number of gaps. -/
def Estimate (wt : α → ℕ) (d Q A r : ℕ) (F : Finset (Finset α)) : Prop :=
  F.card ≤ 2^(A+r) ∧ ∀ z, 10*(r+z) ≤ A →
    (F.filter fun I => ¬∃ e, Step d Q e ∧ Covered wt e (A+1-10*(r+z)) I).card ≤ 2^(A-z)

theorem estimate_of_witness {r : ℕ} (hpos : ∀ x, 0 < wt x) (hi : ∀ I ∈ F, IsIdeal I)
    (hw : ∀ E ⊆ F, E.Nonempty → Witness wt d Q A T r E) :
    Estimate wt d Q A r F := by
  constructor
  · by_cases hn : F.Nonempty
    · exact (hw F (Subset.refl _) hn).count
    · simp [not_nonempty_iff_eq_empty.mp hn]
  · intro z hz
    let E := F.filter fun I => ¬∃ e, Step d Q e ∧ Covered wt e (A+1-10*(r+z)) I
    have he : E ⊆ F := filter_subset _ _
    apply le_of_not_gt
    intro hc
    change 2^(A-z) < E.card at hc
    have hn := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
    obtain ⟨I,hI,ha⟩ := (hw E he hn).extract hpos (fun I h => hi I (he h)) hz hc
    exact (mem_filter.mp hI).2 ha

omit [Fintype α] in
theorem Estimate.count {r : ℕ} (h : Estimate wt d Q A r F) : F.card ≤ 2^(A+r) := h.1

/-- LOCAL inside one fixed incompatible source. -/
theorem source_estimate (hr : Rules wt S d Q h g A T)
    (hh : Q*Q ≤ h) (hneed : initialNeed Q T h ≤ 2*b)
    (hs : ∀ I ∈ source wt d Q h Z, weight wt I ∈ S)
    (hf : ∀ I ∈ F, Rich wt d (2*b) I)
    (ht : ∀ I ∈ F, incompatible wt d Q h ∩ I = Z) :
    Estimate wt d Q A (localCost Q g T) F := by
  refine estimate_of_witness (T := T) hr.pos ?_ ?_
  · intro I hi
    obtain ⟨_,hp,-⟩ := hf I hi
    exact hp.ideal
  · intro E he hn
    exact source_witness hr hh hneed hs (fun I hi => hf I (he hi)) (fun I hi => ht I (he hi)) hn

/-- The finite LOCAL theorem over all incompatible traces jointly.
Here b is the antichain threshold before fixing incompatible positions,
and 2*b is the target multiplicity measured in each original ideal. -/
theorem local_estimate (hr : Rules wt S d Q h g A T)
    (hh : Q*Q ≤ h) (hneed : initialNeed Q T h ≤ 2*b)
    (hs : ∀ I, IsIdeal I → weight wt I ∈ S)
    (ha : AntichainBound wt d Q h b p)
    (hf : ∀ I ∈ F, Rich wt d (2*b) I) :
    Estimate wt d Q A (totalCost Q g T p) F := by
  refine estimate_of_witness (T := T) hr.pos ?_ ?_
  · intro I hi
    obtain ⟨_,hp,-⟩ := hf I hi
    exact hp.ideal
  · intro E he hn
    exact projected_witness hr hh hneed hs ha (fun I hi => hf I (he hi)) hn

end Erdos1183.Terminal

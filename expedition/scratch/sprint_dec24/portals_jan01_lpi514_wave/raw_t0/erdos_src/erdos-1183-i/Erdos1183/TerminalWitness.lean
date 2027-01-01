import Erdos1183.TerminalGrade

/-! A single retained fibre of controlled relative size is enough
both for the count and for extracting all but a prescribed error.
Apply the witness to any chosen subfamily, including the uncovered one. -/

namespace Erdos1183.Terminal

open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {S : Finset ℕ}
variable {d Q h g A T a e R p q r z : ℕ}
variable {B U : Finset α} {F E : Finset (Finset α)}

def Witness (wt : α → ℕ) (d Q A T p : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ e E X t, Step d Q e ∧ E ⊆ F ∧ Varies E X ∧ Light wt e T X ∧
    weight wt X ≤ A*e ∧ t ≤ A ∧ E.card ≤ 2^(A-t) ∧ F.card ≤ 2^(p+t/2)*E.card

omit [PartialOrder α] [DecidableEq α] [Fintype α] in
theorem Witness.lift (hw : Witness wt d Q A T p E) (he : E ⊆ F)
    (hc : F.card ≤ 2^q*E.card) (hr : q+p ≤ r) : Witness wt d Q A T r F := by
  obtain ⟨e,E',X,t,hs,he',hv,hl,hx,ht,hm,hf⟩ := hw
  refine ⟨e,E',X,t,hs,he'.trans he,hv,hl,hx,ht,hm,?_⟩
  calc
    F.card ≤ 2^q*(2^(p+t/2)*E'.card) := hc.trans (Nat.mul_le_mul_left _ hf)
    _ = 2^(q+(p+t/2))*E'.card := by rw [← Nat.mul_assoc,← Nat.pow_add]
    _ ≤ 2^(r+t/2)*E'.card :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

omit [PartialOrder α] [DecidableEq α] [Fintype α] in
theorem Witness.count (hw : Witness wt d Q A T p F) : F.card ≤ 2^(A+p) := by
  obtain ⟨_,E,_,t,-,-,-,-,-,ht,hm,hf⟩ := hw
  calc
    F.card ≤ 2^(p+t/2)*2^(A-t) := hf.trans (Nat.mul_le_mul_left _ hm)
    _ = 2^(p+t/2+(A-t)) := (Nat.pow_add _ _ _).symm
    _ ≤ 2^(A+p) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem exp_lt {m n : ℕ} (h : 2^m < (2:ℕ)^n) : m < n :=
  lt_of_not_ge fun h' => Nat.not_le_of_gt h (Nat.pow_le_pow_right (by decide) h')


theorem Witness.extract (hw : Witness wt d Q A T p F)
    (hpos : ∀ x, 0 < wt x) (hI : ∀ I ∈ F, IsIdeal I)
    (hz : 10*(p+z) ≤ A) (hsize : 2^(A-z) < F.card) :
    ∃ I ∈ F, ∃ e, Step d Q e ∧ Covered wt e (A+1-10*(p+z)) I := by
  obtain ⟨e,E,X,t,hs,he,hv,hl,hx,ht,hm,hf⟩ := hw
  have hc := Nat.lt_of_lt_of_le hsize hf
  have hpow := hc.trans_le (Nat.mul_le_mul_left _ hm)
  rw [← Nat.pow_add] at hpow
  have hq := exp_lt hpow
  have hlarge : 2^(A-2*(p+z)) < E.card := by
    by_contra! hn
    have hk := hc.trans_le (Nat.mul_le_mul_left _ hn)
    rw [← Nat.pow_add] at hk
    have := exp_lt hk
    omega
  obtain ⟨L,G,hc,-,hh,-,I,hi,hlo,hhi⟩ := dense_cube_loss hs.pos
    (fun I hi => hI I (he hi)) hv (hl.gap hpos) hx (by omega) hlarge
  exact ⟨I,he hi,e,hs,L,G,hc,by omega,hlo,hhi⟩

theorem Stage.closed_witness (s : Stage wt S d Q h T B U a e R)
    (hr : Rules wt S d Q h g A T) (hv : Varies F (U \ B))
    (hf : Targets wt d (need h (Q-d/e)) B U F) (hn : F.Nonempty)
    (hc : ∀ I ∈ F, ClosedAt wt d Q h T e B U I) :
    Witness wt d Q A T (g + traceCost Q g) F := by
  let W := exceptions wt e T (U \ B)
  obtain ⟨t,hn',hm⟩ := grade_branch s hr (fun _ h => hf.ideal h) hv hn
  let G := gradeClass F W A t
  obtain ⟨Z,_,hz,hz'⟩ := traces_branch W (F := G) hn'
  let E := fibre F W Z
  have hsub : fibre G W Z ⊆ E := by
    intro I hi
    obtain ⟨hi,hz⟩ := mem_fibre.mp hi
    exact mem_fibre.mpr ⟨gradeClass_sub hi,hz⟩
  obtain ⟨I,hi⟩ := hz
  obtain ⟨C,V,hp⟩ := panel_of_fibre s.valid hv (fun _ h => hf.ideal h)
    (show E.Nonempty from ⟨I,hsub hi⟩)
  obtain ⟨hG,hZ⟩ := mem_fibre.mp hi
  have hgrade := (mem_gradeClass.mp hG).2
  rw [hZ] at hgrade
  refine ⟨e,E,V \ C,t,s.step,filter_subset _ _,hp.variation,hp.light,hp.span s hr,
    hgrade.1,hgrade.2.1,?_⟩
  have hg : (traces G W).card ≤ 2^(traceCost Q g+t/2) := s.grade_trace hr hv hf hc t
  calc
    F.card ≤ 2^g * ((traces G W).card * (fibre G W Z).card) :=
      hm.trans (Nat.mul_le_mul_left _ hz')
    _ ≤ 2^g * (2^(traceCost Q g+t/2) * E.card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hg (card_le_card hsub))
    _ = 2^(g+traceCost Q g+t/2) * E.card :=
      by rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_assoc g]

end Erdos1183.Terminal

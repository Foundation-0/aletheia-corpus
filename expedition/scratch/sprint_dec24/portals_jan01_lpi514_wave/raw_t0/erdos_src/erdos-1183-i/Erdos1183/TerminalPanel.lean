import Erdos1183.TerminalSaturation

/-! The exceptional traces are measured on original ideals.
Normalized intersections and unions give actual light boxes. -/

namespace Erdos1183.Terminal

open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {S : Finset ℕ}
variable {d Q h g A T a e R t : ℕ}
variable {B U C V I J H X Y W Z : Finset α} {F E : Finset (Finset α)}

omit [PartialOrder α] [Fintype α] in
theorem restricted_trace (hy : Y ⊆ W) (ht : W ∩ I = W ∩ J) :
    Y ∩ I = Y ∩ J := by
  calc
    Y ∩ I = Y ∩ (W ∩ I) := by rw [← inter_assoc,inter_eq_left.mpr hy]
    _ = Y ∩ (W ∩ J) := by rw [ht]
    _ = Y ∩ J := by rw [← inter_assoc,inter_eq_left.mpr hy]

/-- The normalization fixes no moving position of the original family.
Every original trace is represented after normalization. -/
theorem trace_window (h : Valid B U) (hv : Varies F (U \ B))
    (hn : F.Nonempty) (hf : ∀ I ∈ F, IsIdeal I)
    (hw : W ⊆ U \ B) (ht : ∀ I ∈ F, W ∩ I = Z) :
    ∃ C V, Valid C V ∧ B ⊆ C ∧ V ⊆ U ∧ Varies F (V \ C) ∧
      W ∩ C = Z ∧ W ∩ V = Z ∧ (∀ I ∈ F, clampIdeal B U I ∈ box C V) ∧
      C = clampIdeal B U (core (· ∈ F)) ∧ V = clampIdeal B U (hull (· ∈ F)) := by
  let C := clampIdeal B U (core (· ∈ F))
  let V := clampIdeal B U (hull (· ∈ F))
  have hc : C ∈ box B U := h.clamp (core_ideal hf)
  have hu : V ∈ box B U := h.clamp (hull_ideal hf)
  have hbox : ∀ I ∈ F, clampIdeal B U I ∈ box C V := by
    intro I hi
    refine mem_box.mpr ⟨(mem_box.mp (h.clamp (hf _ hi))).1,?_,?_⟩
    · exact union_subset_union (Subset.refl _) (inter_subset_inter (core_subset hi) (Subset.refl _))
    · exact union_subset_union (Subset.refl _) (inter_subset_inter (subset_hull hi) (Subset.refl _))
  obtain ⟨I,hi⟩ := hn
  have hI := mem_box.mp (hbox I hi)
  have hvalid : Valid C V :=
    ⟨(mem_box.mp hc).1,(mem_box.mp hu).1,hI.2.1.trans hI.2.2⟩
  refine ⟨C,V,hvalid,(mem_box.mp hc).2.1,(mem_box.mp hu).2.2,?_,?_,?_,hbox,rfl,rfl⟩
  · intro J hj K hk x hx hx'
    have hxv := hv J hj K hk hx hx'
    exact mem_sdiff.mpr ⟨(mem_box.mp (hbox J hj)).2.2 ((clamp_on hxv).mpr hx),
      fun hxc => hx' ((clamp_on hxv).mp ((mem_box.mp (hbox K hk)).2.1 hxc))⟩
  · rw [show C = _ from rfl,clamp_trace hw]
    ext x
    constructor
    · intro hx
      obtain ⟨hxw,hx'⟩ := mem_inter.mp hx
      rw [← ht I hi]
      exact mem_inter.mpr ⟨hxw,core_subset hi hx'⟩
    · intro hx
      have hxw : x ∈ W := inter_subset_left ((ht I hi).symm ▸ hx : x ∈ W ∩ I)
      refine mem_inter.mpr ⟨hxw,mem_core.mpr ?_⟩
      intro J hj
      exact inter_subset_right ((ht J hj).symm ▸ hx : x ∈ W ∩ J)
  · rw [show V = _ from rfl,clamp_trace hw]
    ext x
    constructor
    · intro hx
      obtain ⟨hxw,hx'⟩ := mem_inter.mp hx
      obtain ⟨J,hj,hxj⟩ := mem_hull.mp hx'
      rw [← ht J hj]
      exact mem_inter.mpr ⟨hxw,hxj⟩
    · intro hx
      obtain ⟨hxw,hxi⟩ := mem_inter.mp ((ht I hi).symm ▸ hx : x ∈ W ∩ I)
      exact mem_inter.mpr ⟨hxw,subset_hull hi hxi⟩

structure Panel (wt : α → ℕ) (B U C V : Finset α) (e T : ℕ) (F : Finset (Finset α)) : Prop where
  valid : Valid C V
  lo : B ⊆ C
  hi : V ⊆ U
  variation : Varies F (V \ C)
  light : Light wt e T (V \ C)
  fixed : ∀ I ∈ F, ∀ Y ⊆ exceptions wt e T (U \ B), Y ∩ C = Y ∩ I ∧ Y ∩ V = Y ∩ I

theorem panel_of_fibre (h : Valid B U) (hv : Varies F (U \ B))
    (hf : ∀ I ∈ F, IsIdeal I)
    (hn : (fibre F (exceptions wt e T (U \ B)) Z).Nonempty) :
    ∃ C V, Panel wt B U C V e T (fibre F (exceptions wt e T (U \ B)) Z) := by
  let W := exceptions wt e T (U \ B)
  have hs : fibre F W Z ⊆ F := filter_subset _ _
  obtain ⟨C,V,hc,hl,hu,hv',hC,hV,-,-,-⟩ :=
    trace_window h (hv.sub hs) hn (fun I hi => hf I (hs hi)) (W := W)
      exceptions_sub (Z := Z) (fun _ h => (mem_fibre.mp h).2)
  refine ⟨C,V,hc,hl,hu,hv',?_,?_⟩
  · intro x hx
    by_contra hn
    have hm : x ∈ W := mem_exceptions.mpr ⟨varying_sub hl hu hx,hn⟩
    have hxx : x ∈ W ∩ V := mem_inter.mpr ⟨hm,(mem_sdiff.mp hx).1⟩
    rw [hV,← hC] at hxx
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hxx).2
  · intro I hi Y hy
    have ht := (mem_fibre.mp hi).2
    exact ⟨restricted_trace hy (hC.trans ht.symm),restricted_trace hy (hV.trans ht.symm)⟩


theorem Panel.span (hp : Panel wt B U C V e T F)
    (s : Stage wt S d Q h T B U a e R) (hr : Rules wt S d Q h g A T) :
    weight wt (V \ C) ≤ A*e := by
  obtain ⟨w,hw,hs⟩ := hp.light.span (s.anchor.restrict hp.lo hp.hi)
    hp.valid s.step.pos (s.width_min hr).1
  have := hr.cap s.step hs
  have hm := weight_sdiff_add wt hp.valid.sub
  exact (show weight wt (V \ C) = w*e by omega).le.trans
    (Nat.mul_le_mul_right _ (by omega))

theorem Panel.card (hp : Panel wt B U C V e T F)
    (s : Stage wt S d Q h T B U a e R) (hr : Rules wt S d Q h g A T) : F.card ≤ 2^A := by
  have hle : (V \ C).card * e ≤ A*e := by
    calc
      (V \ C).card * e = ∑ _x ∈ V \ C, e := by rw [sum_const,Nat.nsmul_eq_mul]
      _ ≤ weight wt (V \ C) :=
        sum_le_sum fun x hx => Nat.le_of_dvd (hr.pos x) (hp.light x hx).1
      _ ≤ A*e := hp.span s hr
  exact hp.variation.card.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_mul_le_mul_right hle s.step.pos))

/-- A grade sorts a fibre by its deficit in bits, without real logarithms. -/
def Grade (A t n : ℕ) : Prop :=
  t ≤ A ∧ n ≤ 2^(A-t) ∧ (t = A ∨ 2^(A-(t+1)) < n)

theorem exists_grade {n : ℕ} (hn : n ≤ 2^A) : ∃ t ∈ range (A+1), Grade A t n := by
  let B := (range (A+1)).filter fun t => n ≤ 2^(A-t)
  have hz : 0 ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa using hn⟩
  obtain ⟨t,ht,hmax⟩ := exists_max_image B id ⟨0,hz⟩
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  have hm := Nat.le_of_lt_succ (mem_range.mp ht)
  refine ⟨t,ht,hm,hc,or_iff_not_imp_left.mpr ?_⟩
  intro h
  by_contra! hk
  have hm' : t+1 ≤ t := hmax (t+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),hk⟩)
  omega

noncomputable def gradeClass (F : Finset (Finset α)) (W : Finset α) (A t : ℕ) :
    Finset (Finset α) :=
  F.filter fun I => Grade A t (fibre F W (W ∩ I)).card

omit [PartialOrder α] [Fintype α] in
@[simp] theorem mem_gradeClass : I ∈ gradeClass F W A t ↔
    I ∈ F ∧ Grade A t (fibre F W (W ∩ I)).card := mem_filter

omit [PartialOrder α] [Fintype α] in
theorem gradeClass_sub : gradeClass F W A t ⊆ F := filter_subset _ _

theorem Panel.near (hp : Panel wt B U C V e T F)
    (s : Stage wt S d Q h T B U a e R) (hr : Rules wt S d Q h g A T)
    (hf : ∀ I ∈ F, IsIdeal I) (hgrade : Grade A t F.card) (ht : 5*(t+1) ≤ A) :
    ∃ G, Near wt C V G e T A (5*(t+1)) := by
  have hsize := hgrade.2.2.resolve_left (by omega)
  obtain ⟨_,G,hc,hg,hh,hw,-⟩ := dense_cube_loss s.step.pos hf hp.variation
    (hp.light.gap hr.pos) (hp.span s hr) ht hsize
  exact ⟨G,hp.valid,hp.light,hc.flat,hg,hh.le,hw⟩

theorem grade_branch (s : Stage wt S d Q h T B U a e R) (hr : Rules wt S d Q h g A T)
    (hf : ∀ I ∈ F, IsIdeal I) (hv : Varies F (U \ B)) (hn : F.Nonempty) :
    let W := exceptions wt e T (U \ B)
    ∃ t, (gradeClass F W A t).Nonempty ∧ F.card ≤ 2^g * (gradeClass F W A t).card := by
  intro W
  have hcov : ∀ I ∈ F, ∃ t ∈ range (A+1), I ∈ gradeClass F W A t := by
    intro I hi
    obtain ⟨C,V,hp⟩ := panel_of_fibre s.valid hv hf
      (show (fibre F W (W ∩ I)).Nonempty from ⟨I,mem_fibre.mpr ⟨hi,rfl⟩⟩)
    obtain ⟨t,ht,hg⟩ := exists_grade (hp.card s hr)
    exact ⟨t,ht,mem_gradeClass.mpr ⟨hi,hg⟩⟩
  obtain ⟨t,_,hn',hm⟩ := large_branch F (range (A+1)) (gradeClass F W A) hn hcov
  rw [card_range] at hm
  exact ⟨t,hn',hm.trans (Nat.mul_le_mul_right _ hr.levels)⟩

end Erdos1183.Terminal

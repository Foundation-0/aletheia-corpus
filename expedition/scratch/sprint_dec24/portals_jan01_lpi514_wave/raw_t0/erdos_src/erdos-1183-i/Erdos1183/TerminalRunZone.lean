import Erdos1183.TerminalPeaks
import Erdos1183.TerminalExtract
import Erdos1183.TerminalRunInput
import Erdos1183.TreeReference

/-! Geometry of a RUN segment under the extended cardinality clock.
Take the whole persistent block. Entry weights strictly after the
left endpoint supply the independent light block. -/

namespace Erdos1183.Terminal.Run

open Finset _root_.Erdos1183.Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {x y z : α} {u v t A d : ℕ} {J : Extension α}
variable {I H : Finset α} {wt : α → ℕ} {E : Finset (Finset α)}

noncomputable def zone (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] (u v : ℕ) :=
  possible α v \ required α (u-1)

noncomputable def body (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] (u v : ℕ) :=
  zone α v u

noncomputable def light (J : Extension α) (u v : ℕ) :=
  (J.J v \ J.J u).filter fun x =>
    ∀ y ∈ body α u v, ¬ (x ≤ y ∨ y ≤ x)

noncomputable def rim (J : Extension α) (u v : ℕ) :=
  zone α u v \ (body α u v ∪ light J u v)

@[simp] theorem mem_zone : x ∈ zone α u v ↔ first x ≤ v ∧ u ≤ last x+1 := by
  simp only [zone,mem_sdiff,mem_possible,mem_required]
  omega

@[simp] theorem mem_body : x ∈ body α u v ↔ first x ≤ u ∧ v ≤ last x+1 := mem_zone

theorem zone_card (hc : Cap α A) (ht : t ≤ Fintype.card α) :
    (zone α t t).card ≤ 2*A+1 := by
  have ht' : t-1 ≤ Fintype.card α := by omega
  have h1 := hc.gap ht
  have h2 := hc.gap ht'
  have h3 := card_required α ht
  have h4 := card_possible α ht'
  rw [zone,card_sdiff_of_subset (required_possible α (Nat.sub_le _ _))]
  omega

theorem body_sub (hu : u ≤ t) (hv : t ≤ v) : body α u v ⊆ zone α t t := by
  intro x hx
  obtain ⟨h1,h2⟩ := mem_body.mp hx
  exact mem_zone.mpr ⟨h1.trans hu,hv.trans h2⟩

theorem body_convex (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] (u v : ℕ) :
    ConvexPart (body α u v) := by
  intro x y z hx hz hxy hyz
  exact mem_body.mpr ⟨(first_strict.monotone hyz).trans (mem_body.mp hz).1,
    (mem_body.mp hx).2.trans (Nat.add_le_add_right (last_strict.monotone hxy) 1)⟩

theorem light_apart (J : Extension α) (u v : ℕ) :
    _root_.Erdos1183.Terminal.Apart (body α u v) (light J u v) := by
  intro x y hx hy h
  exact (mem_filter.mp hy).2 _ hx h.symm

theorem light_convex (J : Extension α) (hu : u ≤ v) (hv : v ≤ Fintype.card α) :
    ConvexPart (light J u v) := by
  intro x y z hx hz hxy hyz
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  obtain ⟨hz,hb⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨J.ideal _ hv hyz (mem_sdiff.mp hz).1,
    fun h => (mem_sdiff.mp hx).2 (J.ideal _ (hu.trans hv) hxy h)⟩,?_⟩
  intro w hw hh
  rcases hh with h | h
  · exact ha _ hw (Or.inl (hxy.trans h))
  · exact hb _ hw (Or.inr (h.trans hyz))

theorem light_entry (hv : v ≤ Fintype.card α) (hx : x ∈ light J u v) :
    u < J.entry x ∧ J.entry x ≤ v := by
  obtain ⟨hv',hu'⟩ := mem_sdiff.mp (mem_filter.mp hx).1
  have h := (J.mem x v hv).mp hv'
  by_cases hle : u ≤ v
  · exact ⟨lt_of_not_ge (fun e => hu' ((J.mem x u (hle.trans hv)).mpr e)),h⟩
  · exact (hu' (J.inc (by omega : v ≤ u) hv')).elim

theorem light_sub (hv : v ≤ Fintype.card α) : light J u v ⊆ zone α u v := by
  intro x hx
  obtain ⟨h1,h2⟩ := light_entry hv hx
  exact mem_zone.mpr ⟨(J.valid x).1.trans h2,h1.le.trans (J.valid x).2⟩

theorem rim_sub (J : Extension α) (hu : u ≤ v) (hv : v ≤ Fintype.card α) :
    rim J u v ⊆ zone α u u ∪ zone α v v := by
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  obtain ⟨hx1,hx2⟩ := mem_zone.mp hx
  by_contra h
  have h1 : u < first x := lt_of_not_ge fun he =>
    h (mem_union_left _ (mem_zone.mpr ⟨he,hx2⟩))
  have h2 : last x+1 < v := lt_of_not_ge fun he =>
    h (mem_union_right _ (mem_zone.mpr ⟨hx1,he⟩))
  apply hn
  apply mem_union_right
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(J.mem _ _ hv).mpr ((J.valid x).2.trans h2.le),
    fun hm => h1.not_ge ((J.valid x).1.trans ((J.mem _ _ (hu.trans hv)).mp hm))⟩,?_⟩
  intro y hy hxy
  obtain ⟨hy1,hy2⟩ := mem_body.mp hy
  rcases hxy with h | h
  · exact h1.not_ge ((first_strict.monotone h).trans hy1)
  · exact h2.not_ge (hy2.trans (Nat.add_le_add_right (last_strict.monotone h) _))

theorem rim_card (hc : Cap α A) (J : Extension α) (hu : u ≤ v) (hv : v ≤ Fintype.card α) :
    (rim J u v).card ≤ 2*(2*A+1) :=
  (card_le_card (rim_sub J hu hv)).trans ((card_union_le _ _).trans
    (by rw [two_mul]; exact Nat.add_le_add (zone_card hc (hu.trans hv)) (zone_card hc hv)))

theorem rim_disjoint (J : Extension α) (u v : ℕ) : Disjoint (body α u v) (rim J u v) :=
  disjoint_sdiff.mono_left subset_union_left

theorem varies (J : Extension α)
    (he : ∀ I ∈ E, IsIdeal I ∧ u ≤ I.card ∧ I.card ≤ v) :
    _root_.Erdos1183.Terminal.Varies E ((body α u v ∪ rim J u v) ∪ light J u v) := by
  intro I hi T ht x hx hn
  have hpossible := (mem_box.mp (ideal_in_box (he I hi).1 rfl)).2.2 hx
  have hrequired : x ∉ required α T.card :=
    fun h => hn ((mem_box.mp (ideal_in_box (he T ht).1 rfl)).2.1 h)
  have hm : x ∈ zone α u v := mem_sdiff.mpr
    ⟨possible_mono α (he I hi).2.2 hpossible,
      fun h => hrequired (required_mono α ((Nat.sub_le _ _).trans (he T ht).2.1) h)⟩
  simp only [rim,mem_union,mem_sdiff]
  tauto

theorem peaks_extended (hp : _root_.Erdos1183.Terminal.Peaks wt d I H) : H ⊆ zone α I.card I.card := by
  intro x hx
  have hi := (mem_box.mp (ideal_in_box hp.ideal rfl)).2.2 (hp.sub hx)
  have he : IsIdeal (I.erase x) := by
    intro y z hyz hz
    obtain ⟨hn,hz⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨fun he => hn (((hp.maximal (he.symm ▸ hx) hz hyz).symm).trans he),
      hp.ideal hyz hz⟩
  refine mem_sdiff.mpr ⟨hi,?_⟩
  intro h
  have hcard := card_erase_of_mem (hp.sub hx)
  exact notMem_erase x I ((mem_box.mp (ideal_in_box he hcard)).2.1 h)

end Erdos1183.Terminal.Run

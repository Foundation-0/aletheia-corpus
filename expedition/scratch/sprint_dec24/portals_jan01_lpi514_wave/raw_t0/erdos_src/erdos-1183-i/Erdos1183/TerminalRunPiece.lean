import Erdos1183.TerminalRunKey

/-! A run is a block of high targets with one clock index at one
weight scale. Every omitted time between its extremes remains
uncovered, by the persistent antichain at either endpoint. -/

namespace Erdos1183.Terminal.Run

open Finset _root_.Erdos1183.Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {x : α} {u v t H M D h d s : ℕ} {J : Extension α} {wt : α → ℕ}
variable {I G : Finset α} {E : Finset (Finset α)} {C : Finset Tile}

def High (wt : α → ℕ) (D h : ℕ) (I : Finset α) :=
  ∃ d, D ≤ d ∧ d < 2*D ∧ Rich wt d h I

noncomputable def family (J : Extension α) (wt : α → ℕ) (C : Finset Tile)
    (H M D h s : ℕ) :=
  (outside α C).filter fun I => High wt D h I ∧ index J wt H M I.card = s

def relevant (wt : α → ℕ) (F : Finset α) (D : ℕ) :=
  (F.image wt).filter fun d => D ≤ d ∧ d < 2*D

def Blocked (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α]
    (C : Finset Tile) (h : ℕ) : Prop :=
  ∀ T ∈ C, ∀ X ⊆ T.fixedPart α, Anti X → X.card < h

structure Piece (J : Extension α) (wt : α → ℕ) (C : Finset Tile)
    (H M D h : ℕ) (E : Finset (Finset α)) (u v : ℕ) : Prop where
  scale : H < D
  count : 0 < h
  stable : Stable J wt H M u v
  lower : ∃ I ∈ E, I.card = u
  upper : ∃ I ∈ E, I.card = v
  target : ∀ I ∈ E, IsIdeal I ∧ High wt D h I ∧ missed C I.card ∧ u ≤ I.card ∧ I.card ≤ v

theorem family_piece (hd : H < D) (hh : 0 < h)
    (hn : (family J wt C H M D h s).Nonempty) :
    ∃ u v, Piece J wt C H M D h (family J wt C H M D h s) u v := by
  obtain ⟨I,hi,hlo⟩ := exists_min_image _ Finset.card hn
  obtain ⟨L,hl,hhi⟩ := exists_max_image _ Finset.card hn
  refine ⟨I.card,L.card,hd,hh,⟨hlo _ hl,card_le_univ L,?_⟩,⟨_,hi,rfl⟩,⟨_,hl,rfl⟩,?_⟩
  · exact (mem_filter.mp hi).2.2.trans (mem_filter.mp hl).2.2.symm
  · intro X hx
    obtain ⟨hX,hh,_⟩ := mem_filter.mp hx
    obtain ⟨hI,ht⟩ := mem_filter.mp hX
    exact ⟨mem_ideals.mp hI,hh,fun T hT hc =>
      (mem_sdiff.mp ht).2 (mem_timesOf.mpr ⟨T,hT,hc⟩),hlo _ hx,hhi _ hx⟩

namespace Piece

variable (P : Piece J wt C H M D h E u v)

include P

theorem nonempty : E.Nonempty := by obtain ⟨I,hi,_⟩ := P.lower; exact ⟨I,hi⟩

theorem varies : Varies E ((body α u v ∪ rim J u v) ∪ light J u v) :=
  Run.varies J (fun _ hi => ⟨(P.target _ hi).1,(P.target _ hi).2.2.2⟩)

theorem heavy_body (hi : I ∈ E) (hp : Peaks wt d I G) (hd : D ≤ d) : G ⊆ body α u v := by
  intro x hx
  have hh := mem_zone.mp (peaks_extended hp hx)
  have ht := (P.target _ hi).2.2.2
  exact P.stable.heavy (mem_zone.mpr ⟨hh.1.trans ht.2,ht.1.trans hh.2⟩)
    (by rw [hp.equal _ hx]; exact P.scale.trans_le hd)

theorem peaks : HasPeaks wt E (body α u v) (relevant wt (body α u v) D) h := by
  intro I hi
  obtain ⟨d,hd,hhi,G,hp,hc⟩ := (P.target I hi).2.1
  have hsub := P.heavy_body hi hp hd
  obtain ⟨x,hx⟩ := card_pos.mp (P.count.trans_le hc)
  exact ⟨d,mem_filter.mpr ⟨mem_image.mpr ⟨x,hsub hx,hp.equal _ hx⟩,hd,hhi⟩,G,hsub,hp,hc⟩

theorem flat : ∃ d, D ≤ d ∧ d < 2*D ∧ ∃ G ⊆ body α u v, Flat wt d G ∧ h ≤ G.card := by
  obtain ⟨I,hi⟩ := P.nonempty
  obtain ⟨d,hd,G,hs,hp,hc⟩ := P.peaks I hi
  exact ⟨d,(mem_filter.mp hd).2.1,(mem_filter.mp hd).2.2,G,hs,hp.flat,hc⟩

theorem missed_all (hb : Blocked α C h) (hu : u ≤ t) (hv : t ≤ v) : missed C t := by
  obtain ⟨I,hi,rfl⟩ := P.lower
  obtain ⟨L,hl,rfl⟩ := P.upper
  intro T hT ht
  have hleft := (P.target _ hi).2.2.1 T hT
  have hright := (P.target _ hl).2.2.1 T hT
  unfold Tile.Contains at hleft hright ht
  have h1 : I.card < T.b := by omega
  have h2 : T.c < L.card := by omega
  obtain ⟨d,_,_,G,hg,hflat,hcard⟩ := P.flat
  have hs : G ⊆ T.fixedPart α := by
    intro x hx
    obtain ⟨hf,hl⟩ := mem_body.mp (hg hx)
    have hw := T.width
    apply Tile.mem_fixedPart.mpr
    unfold span
    omega
  exact (hb _ hT G hs hflat.anti).not_ge hcard

theorem charged_light (hb : Blocked α C h) :
    light J u v ⊆ univ.filter fun x => missed C (J.entry x) := by
  intro x hx
  obtain ⟨h1,h2⟩ := light_entry P.stable.bound hx
  exact mem_filter.mpr ⟨mem_univ _,P.missed_all hb h1.le h2⟩

theorem constant_index (hu : u ≤ t) (hv : t ≤ v) :
    index J wt H M t = index J wt H M u :=
  le_antisymm ((index_mono J wt H M hv).trans_eq P.stable.same.symm) (index_mono J wt H M hu)

end Piece
end Erdos1183.Terminal.Run

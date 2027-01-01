import Foundations.PovedaReflect

/-! Given a club and a small trace requirement, choose a point below
which every condition lies in the image club. End extension fixes
the prescribed trace throughout this cone. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
variable (w : Founded M κ g)

abbrev relation (w : Founded M κ g) (P : Z) :=
  endSteps (w.map (rankIn M κ)) (w.map P)

theorem Site.base (s : Site M κ U P) : Base w.target (w.map P) (relation w P) :=
  step_base w.model_target.1 (w.elem.maps (w.model.1.rank_mem w.card.2.1.1))
    (w.elem.maps s.club.member)

theorem Site.cone (s : Site M κ U P) (unb : UnboundedSupercompacts M)
    (c : ClosedUnbounded M U C) (hx : X ∈ rankIn M κ) (hy : Y ∈ rankIn M κ) :
    ∃ S, Point w U P S ∧ X ∈ S ∧ Y ∈ S ∧
      ∀ a ∈ w.map P, imageSupport w.map S ⊆ a → a ∈ w.map C := by
  have m := w.model.1
  obtain ⟨D,hd,r⟩ := control w.model unb s.levels c
  have l := (Requested.count (κ := κ) m hd s.levels.member).both m
    ((Requested.point (low hx)).both m (Requested.point (low hy)))
  obtain ⟨S,h,k⟩ := s.supply w unb l (by
    intro z hz
    rcases mem_union.mp hz with e|e
    · exact (countable_parts hd).2 e
    rcases mem_union.mp e with t|t
    · exact (mem_singleton.mp t).symm ▸ s.sub hx
    · exact (mem_singleton.mp t).symm ▸ s.sub hy)
  have f : Expressible (fun _ (v : Fin 3 → Z) =>
      ∀ a ∈ v 0, (∀ z ∈ v 1, z ∈ a) → a ∈ v 2) := by firstOrder
  have u : ∀ a ∈ w.map P, (∀ z ∈ w.map D, z ∈ a) → a ∈ w.map C :=
    (f.transfer w.elem m.trans w.trans ![P,D,C] (by
      intro i; fin_cases i; exact s.club.member; exact (countable_parts hd).1; exact c.member)).mp
        (fun _ q b => r _ (s.club.domain q) (s.basic _ q) (fun _ e => b _ e))
  refine ⟨_,h,k (by simp),k (by simp),?_⟩
  intro a ha t
  apply u a ha
  have eq : w.map D = imageSupport w.map D := countable_image m w.image hd
  rw [eq]
  exact fun _ e => t (subset_seed w.map (fun _ v => k (mem_union.mpr (.inl v))) e)

theorem Point.trace (p : Point w U P S) (l : X ∈ S) (hx : X ∈ rankIn M κ)
    (e : EndExtends (w.map (rankIn M κ)) (imageSupport w.map S) a) :
    Restricts (w.map X) a (imageSupport w.map X) := by
  have z := (w.elem.mem (low hx) (w.model.1.rank_mem w.card.2.1.1)).mp hx
  have eq := e.agree (mem_range.mpr ⟨⟨_,l⟩,rfl⟩) z
  have d : Restricts (w.map X) (imageSupport w.map S) (imageSupport w.map X) :=
    restrict_seed w.model.1 w.image (low hx) p.member (fun _ h => p.segment _ l hx _ h)
  rw [d.unique Tower.trace,← eq]
  exact Tower.trace

theorem Site.dense (s : Site M κ U P) (unb : UnboundedSupercompacts M)
    (c : ClosedUnbounded M U C) (hx : X ∈ rankIn M κ) (hy : Y ∈ rankIn M κ)
    (d : ∀ p ∈ w.map P, ∃ q ∈ D, relates (relation w P) q p) :
    ∃ a ∈ w.map P, a ∈ D ∧ a ∈ w.map C ∧ w.map X ∈ a ∧
      Restricts (w.map X) a (imageSupport w.map X) ∧
      Restricts (w.map Y) a (imageSupport w.map Y) := by
  obtain ⟨S,h,x,y,k⟩ := s.cone w unb c hx hy
  obtain ⟨a,ha,r⟩ := d _ h.cond
  have l := (s.base w).left r
  have e := (pair_filterPairs.mp r).2
  exact ⟨_,l,ha,k _ l (fun _ z => e.1 _ z),e.1 _ (mem_range.mpr ⟨⟨_,x⟩,rfl⟩),h.trace w x hx e,h.trace w y hy e⟩

end
end UniversalDet.Foundations.Poveda

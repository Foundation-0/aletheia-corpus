import Foundations.OrderUniform

/-! A condition inside the pointwise image of a small support
can be extended inside the pointwise image of the ambient set to
decide its score. -/
namespace UniversalDet.Foundations.OrderTest
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}
open Blend
variable {β' ξ : Ord}
open Foundation

variable (w : Founded M κ g)

theorem link_map (hf : f ∈ ops M U) (hu : U ∈ M) (hx : x ∈ U) (hy : y ∈ U)
    (e : Tower.Link f x y z) : Tower.Link (w.map f) (w.map x) (w.map y) (w.map z) := by
  have m := w.model.1
  have h := w.elem.entry m.trans w.trans (book_iff.mp hf).1 e
  rwa [w.pair_map (m.trans _ hu hx) (m.trans _ hu hy)] at h

theorem recover_value (hf : f ∈ ops M U) (hu : U ∈ M) (hx : x ∈ U) (hy : y ∈ U)
    (e : Tower.Link (w.map f) (w.map x) (w.map y) z) :
    ∃ a ∈ U, Tower.Link f x y a ∧ w.map a = z := by
  obtain ⟨_,i,t⟩ := Blend.value hf hx hy
  obtain ⟨j,u⟩ := book_iff.mp hf
  exact ⟨_,i,t,w.elem.unique w.model.1.trans w.trans j (isFunc_unique u) (link_map w hf hu hx hy t) e⟩

theorem generated_sub (hu : U ∈ M) (r : Γ ∈ CountableIn M (ops M U))
    (h : B ∈ CountableIn M U) (l : p ⊆ imageSupport w.map U)
    (t : Generated (w.map Γ) (w.map B) p q) : q ⊆ imageSupport w.map U := by
  have a : w.map Γ = imageSupport w.map Γ := countable_image w.model.1 w.image r
  have b : w.map B = imageSupport w.map B := countable_image w.model.1 w.image h
  rw [a,b] at t
  intro z hz
  obtain ⟨_,i,_,j,_,k,e⟩ := t _ hz
  obtain ⟨f,rfl⟩ := mem_range.mp i
  obtain ⟨x,rfl⟩ := mem_range.mp (l j)
  obtain ⟨y,rfl⟩ := mem_range.mp k
  obtain ⟨_,v,_,g⟩ := recover_value w ((countable_parts r).2 f.property) hu x.property
    ((countable_parts h).2 y.property) e
  exact mem_range.mpr ⟨⟨_,v⟩,g⟩

theorem resolve_inside (cnt : (M : Set Z).Countable) (ρ : Rich M κ U Γ J L)
    (x : X ∈ M) (o : X.IsOrdinal) (h : S ∈ M) (l : SmallSet M (rankIn M κ) S) (s : S ⊆ U)
    (i : p ∈ w.map (conditions M U Γ)) (r : p ⊆ imageSupport w.map S) :
    ∃ q ∈ w.map (conditions M U Γ), q ⊆ imageSupport w.map U ∧
      relates (relation w (conditions M U Γ)) q p ∧
      Stops w.target (w.map (conditions M U Γ)) (relation w (conditions M U Γ)) q
        (score w.target (w.map (conditions M U Γ)) (relation w (conditions M U Γ)) (w.map X) p)
        (w.map X) := by
  have m := w.model.1
  have c := ρ.site
  have y := ρ.prepared.basis.count
  obtain ⟨B,b,u⟩ := uniform w.model w.card cnt ρ x o h l
  have t := uniform_map m w.image w.model_target.1 (m.rank_mem w.card.2.1.1) c.club.member x h
    (countable_parts y).1 (countable_parts b).1 u
  obtain ⟨q,j,f,g'⟩ := t _ i (fun _ v => Persist.seed_in m w.image h (r v))
  have ct : (w.target : Set Z).Countable := (extension_countable cnt g).mono (fun _ t => w.internal t)
  exact ⟨_,j,generated_sub w c.levels.member y b (fun _ v => subset_seed _ s (r v)) g',
    (resolves_iff (c.base w) ct (w.elem.maps x) i).mp f⟩

end
end UniversalDet.Foundations.OrderTest

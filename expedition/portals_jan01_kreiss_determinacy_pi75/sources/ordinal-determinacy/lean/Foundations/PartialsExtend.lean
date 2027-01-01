import Foundations.PartialsOrder

/-! Push a partial generic through a prescribed compatible condition.
Only bounded columns are added within the tower extension. -/
namespace UniversalDet.Foundations.Partials
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}
open Fusion

theorem add (w : Founded M κ g) (l : α ≤ β) (r : β < κ)
    (a : LevyGeneric M α H) (hh : H ∈ extension M g) (hq : q ∈ band α β) :
    ∃ G ∈ extension M g, LevyGeneric M β G ∧ G ∩ levy α = H ∧ q ∈ G := by
  have m := w.model.1
  have u := small_levy m w.card (l.trans_lt r)
  have b := small_band m w.card (l.trans_lt r) r
  obtain ⟨K,hk,k,t⟩ := supply w u a hh b hq
  have s := band_split l
  have y := Preserve.low u
  have z := Preserve.low b
  have f := s.combine m y z a k
  have x := Preserve.low (small_levy m w.card r)
  have e := s.merge_world m x y z a k
  have h := (revBase m x).generic_mem f
  rw [e] at h
  have v := w.forcing.zf w.gen
  obtain ⟨p,hp⟩ := a.nonempty
  exact ⟨_,extension_inside v (extension_inside v (w.forcing.ground w.gen) hh) hk h,
    f,s.recover a k,merged.mpr ⟨s.right hq,_,hp,_,t,fun _ j => mem_union.mpr (.inr j)⟩⟩

theorem fit (m : ModelsZF M) (cnt : (M : Set Z).Countable) (l : α ≤ β)
    (ha : α.toZFSet ∈ M) (hb : β.toZFSet ∈ M)
    (a : LevyGeneric M α H) (d : D ∈ openSets M (levy β) (reverse (levy β))) :
    ∃ p ∈ D, ∃ x ∈ H, ∃ y ∈ band α β, p = x ∪ y := by
  have u := levy_in m ha
  have b := revBase m u
  have k := band_mem m hb ha
  have c := revBase (b.zf a) (b.ground a k)
  obtain ⟨K,f,_⟩ := c.through (extension_countable cnt H) (band_top _ _).1
  have s := band_split l
  have h := s.combine m u k a f
  obtain ⟨p,hp,t⟩ := h.meet _ (openSets_iff.mp d).1 (openSets_iff.mp d).2
  obtain ⟨x,hx,y,hy,r⟩ := s.decompose h hp
  rw [s.recover a f] at hx
  exact ⟨_,t,_,hx,_,(mem_inter.mp hy).2,r⟩

theorem hit (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (l : α < β) (r : β ≤ κ) (lim : IsSuccLimit β) (big : Ordinal.omega0 < β)
    (a : LevyGeneric M α H) (hh : H ∈ extension M g)
    (d : D ∈ openSets M (levy β) (reverse (levy β))) :
    ∃ p ∈ D, ∃ G ∈ conditions M κ (extension M g), H ⊆ G ∧ p ∈ G := by
  have m := w.model.1
  have ha := Limit.Packing.low m w.card.2.1.1 (l.trans_le r)
  have hb : β.toZFSet ∈ M := by
    rcases r.eq_or_lt with e|e
    · exact e.symm ▸ w.card.2.1.1
    exact Limit.Packing.low m w.card.2.1.1 e
  obtain ⟨p,hp,x,hx,y,hy,e⟩ := fit m cnt l.le ha hb a d
  have t := (openSets_iff.mp d).2.1 _ hp
  let γ := max α (Order.succ y.rank)
  have s : γ < β := max_lt l (lim.succ_lt (condition_rank lim big (mem_sep.mp hy).1))
  have q : y ∈ band α γ := mem_sep.mpr
    ⟨restrict_rank (mem_sep.mp hy).1 ((lt_succ _).trans_le (le_max_right _ _)),(mem_sep.mp hy).2⟩
  obtain ⟨G,hg,f,k,u⟩ := add w (le_max_left _ _) (s.trans_le r) a hh q
  have i : H ⊆ G := fun _ z => (mem_inter.mp (k.symm ▸ z : _ ∈ G ∩ levy α)).1
  obtain ⟨z,hz,j,b⟩ := together f (i hx) u
  have c : p ⊆ z := by
    rw [e]
    exact fun _ h => (mem_union.mp h).elim (fun l => j l) (fun l => b l)
  have o := levy_bound (levy_mem.mp (f.cond _ hz))
  exact ⟨_,hp,_,inside.mpr ⟨hg,_,s.trans_le r,f⟩,i,up f hz
    (restrict_columns t (fun _ t => t) (fun _ h => o (c h))) c⟩

end
end UniversalDet.Foundations.Partials

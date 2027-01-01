import Foundations.PartialsRecover

/-! Each sequence from the tower world on a ground alphabet
is read by a bounded ground table on a partial generic. -/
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

def readsFrom (K B H Y : Z) := ∃ T ∈ K, ∀ x ∈ B, x ∈ Y ↔ ∃ r ∈ H, pair x r ∈ T

theorem table (m : ModelsZF M) (hk : κ.toZFSet ∈ M) (l : α < κ) (h : LevyGeneric M α H)
    (hb : B ∈ M) (hy : Y ∈ extension M H) :
    readsFrom ((prod B (levy κ)).powerset ∩ M) B H Y := by
  have b := levy_order m (Limit.Packing.low m hk l)
  obtain ⟨T,t,z,_⟩ := positive_table b h hy hb
  have d := m.intersection (m.product hb (levy_in m hk)) t
  refine ⟨_,mem_inter.mpr ⟨mem_powerset.mpr (fun _ x => (mem_inter.mp x).1),d⟩,?_⟩
  intro x hx
  rw [z _ hx]
  exact exists_congr fun r => and_congr_right fun hr =>
    ⟨fun k => mem_inter.mpr ⟨pair_mem_prod.mpr ⟨hx,levy_mono l.le (h.cond _ hr)⟩,k⟩,
      fun k => (mem_inter.mp k).2⟩

theorem read_mem (v : ModelsZF V) (hk : K ∈ V) (hb : B ∈ V)
    (hh : H ∈ V) (s : Y ⊆ B) (r : readsFrom K B H Y) : Y ∈ V := by
  obtain ⟨T,t,e⟩ := r
  have c : Expressible (fun _ (u : Option (Fin 2) → Z) =>
    ∃ p ∈ u (some 0), pair (u none) p ∈ u (some 1)) := by firstOrder
  have z : Y = B.sep fun x => ∃ p ∈ H, pair x p ∈ T := by
    ext x
    exact ⟨fun h => mem_sep.mpr ⟨s h,(e _ (s h)).mp h⟩,
      fun h => (e _ (mem_sep.mp h).1).mpr (mem_sep.mp h).2⟩
  rw [z]
  exact c.sep v hb ![H,T] (by intro i; fin_cases i; exact hh; exact v.trans _ hk t)

theorem taller (w : Founded M κ g) (h : H ∈ body M κ g) :
    ∃ α < κ, Ordinal.omega0 < α ∧ ∃ G ∈ extension M g, LevyGeneric M α G ∧ H ⊆ G := by
  obtain ⟨hh,β,l,t⟩ := inside.mp h
  let α := Order.succ (max β Ordinal.omega0)
  have k : α < κ := (w.card.2.1.limit w.model.1 w.card.1.le).succ_lt (max_lt l w.card.1)
  have a : β < α := (le_max_left _ _).trans_lt (lt_succ _)
  obtain ⟨G,hg,u,e,_⟩ := add w a.le k t hh (band_top _ _).1
  exact ⟨_,k,(le_max_right _ _).trans_lt (lt_succ _),_,hg,u,
    fun _ z => (mem_inter.mp (e.symm ▸ z : _ ∈ G ∩ levy β)).1⟩

theorem captured (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (f : RevGen (extension M g) (body M κ g) F)
    (hx : X ∈ M) (u : Play (Letter X)) (hu : playZ u ∈ extension M g) :
    playZ u ∈ extension M (⋃₀ F) := by
  let B := prod omegaZ X
  let K := (prod B (levy κ)).powerset ∩ M
  have m := w.model.1
  have b := base w
  have hb := m.product m.omega_mem hx
  have hk := m.power _ (m.product hb (levy_in m w.card.2.1.1))
  have i := w.forcing.ground w.gen
  have c : Expressible (fun _ (v : Option (Fin 3) → Z) =>
    readsFrom (v (some 0)) (v (some 1)) (v none) (v (some 2))) := by
    unfold readsFrom
    firstOrder
  have d := c.sep b.model b.order.conditions ![K,B,playZ u] (by
    intro j; fin_cases j; exact i hk; exact i hb; exact hu)
  obtain ⟨G,hG,t⟩ := revMeet b.model b.order.conditions f d sep_subset (by
    intro A hA
    obtain ⟨α,l,r,H,hh,j,s⟩ := taller w (f.cond _ hA)
    obtain ⟨β,k,_,_,J,hj,y,e,z⟩ := capture w cnt unb r l j hh hx u hu l
    exact ⟨_,mem_sep.mpr ⟨inside.mpr ⟨hj,_,k,y⟩,table m w.card.2.1.1 k y hb z⟩,
      fun _ q => (mem_inter.mp (e.symm ▸ s q : _ ∈ J ∩ levy α)).1⟩)
  have a := full w cnt f
  have z := levy_order m w.card.2.1.1
  have j := z.ground a
  exact read_mem (z.zf a) (j hk) (j hb)
    (part_in w a (f.cond _ hG) (fun _ y => mem_sUnion.mpr ⟨_,hG,y⟩))
    (play_isFunc u).1 (mem_sep.mp t).2

end
end UniversalDet.Foundations.Partials

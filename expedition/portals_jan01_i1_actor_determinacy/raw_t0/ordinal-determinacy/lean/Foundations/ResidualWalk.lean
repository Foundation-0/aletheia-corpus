import Foundations.ResidualTraces

/-! A single internal walk through the two-step traces and all
ground dense sets of the collapse at the trace height. -/
namespace UniversalDet.Foundations.Residual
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
variable {τ σ ν u v : Z}
open Double
variable {s : Z}

def Satisfies (g K E D G Y : Z) :=
  (Y ∈ E → Presents g K Y G) ∧ (Y ∈ D → ∃ x ∈ G, x ∈ Y)

theorem walk (v : ModelsZFC V) (hg : g ∈ V) (hk : K ∈ V) (hb : B ∈ V) (nb : B.Nonempty)
    (he : E ∈ CountableIn V E) (hd : D ∈ CountableIn V D) (ne : D.Nonempty)
    (s : ∀ G ∈ B, ∀ Y ∈ E ∪ D, ∃ J ∈ B, G ⊆ J ∧ Satisfies g K E D J Y) :
    ∃ f : Play (Letter B), playZ f ∈ V ∧
      (∀ i, (f i).val ⊆ (f (i+1)).val) ∧ ∀ Y ∈ E ∪ D, ∃ i, Satisfies g K E D (f i).val Y := by
  have e := (countable_parts he).1
  have d := (countable_parts hd).1
  let O := filterPairs (prod B (E ∪ D)) (Satisfies g K E D)
  have o : O ∈ V := by
    let j := fun i : Fin 5 => some (some (some i))
    apply Tower.table_mem v.1 (v.1.product hb (v.1.un e d)) ![g,K,E,D,graphOn K (val g)]
      (by
        intro i; fin_cases i
        exact hg; exact hk; exact e; exact d; exact Seed.val_graph v.1 hk hg) _
      (fun _ r =>
        (r none ∈ r (j 2) → ∃ p ∈ r (j 0), ∃ τ ∈ r (j 1), pair p τ ∈ r none ∧
          pair τ (r (some none)) ∈ r (j 4)) ∧
        (r none ∈ r (j 3) → ∃ x ∈ r (some none), x ∈ r none))
    · firstOrder
    intro x _ y _ z _
    change ((y ∈ E → ∃ p ∈ g, ∃ τ ∈ K, pair p τ ∈ y ∧ pair τ x ∈ graphOn K (val g)) ∧
      (y ∈ D → ∃ u ∈ x, u ∈ y)) ↔ _
    apply and_congr_left
    intro _
    constructor
    · intro h i
      obtain ⟨_,a,_,b,c,l⟩ := h i
      exact ⟨_,a,_,b,c,(pair_graphOn.mp l).2⟩
    intro h i
    obtain ⟨_,a,_,b,c,l⟩ := h i
    exact ⟨_,a,_,b,c,pair_graphOn.mpr ⟨b,l⟩⟩
  have c := count_binary v (count_mono he (fun _ k => mem_union.mpr (.inl k) : E ⊆ E ∪ D))
    (count_mono hd (fun _ k => mem_union.mpr (.inr k)))
  obtain ⟨x,hx⟩ := ne
  obtain ⟨f,hf,l,k⟩ := cover_countable (revBase v.1 hb) (dc_zfc v) o c
    ⟨_,mem_union.mpr (.inr hx)⟩ nb (by
      intro G hG Y hY
      obtain ⟨J,hJ,t,u⟩ := s _ hG _ hY
      exact ⟨_,hJ,reverse_mem.mpr ⟨hJ,hG,t⟩,pair_filterPairs.mpr
        ⟨pair_mem_prod.mpr ⟨hJ,hY⟩,u⟩⟩)
  refine ⟨_,hf,fun i => (reverse_mem.mp (l i)).2.2,?_⟩
  intro Y hY
  obtain ⟨i,j⟩ := k _ hY
  exact ⟨i,(pair_filterPairs.mp j).2⟩

namespace Session
variable (w : Session M κ β F g)
include w

theorem advance (h : G ∈ block M κ (rankIn M β) g) (Y : Z) :
    ∃ J ∈ block M κ (rankIn M β) g, G ⊆ J ∧ Satisfies g (rankIn M κ)
      (traces M κ F (rankIn M β)) (Partials.needs M β) J Y := by
  have k : ∃ H ∈ block M κ (rankIn M β) g, G ⊆ H ∧
      (Y ∈ Partials.needs M β → ∃ x ∈ H, x ∈ Y) := by
    by_cases t : Y ∈ Partials.needs M β
    · obtain ⟨_,i,l,r⟩ := w.hit h t
      exact ⟨_,i,l,fun _ => r⟩
    exact ⟨_,h,fun _ i => i,fun i => (t i).elim⟩
  obtain ⟨H,i,l,r⟩ := k
  by_cases t : Y ∈ traces M κ F (rankIn M β)
  · obtain ⟨_,j,a,b⟩ := w.dense i t
    refine ⟨_,j,fun _ x => a (l x),fun _ => b,?_⟩
    intro u
    obtain ⟨_,x,z⟩ := r u
    exact ⟨_,a x,z⟩
  exact ⟨_,i,l,fun e => (t e).elim,r⟩

end Session
end
end UniversalDet.Foundations.Residual

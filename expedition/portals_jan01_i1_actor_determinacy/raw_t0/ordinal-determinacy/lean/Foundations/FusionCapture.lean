import Foundations.FusionExchange

/-! End-extend a partial ground collapse generic to include a given
sequence in its extension. The upper bound may be chosen arbitrarily
far up the tower, and both generics live in the tower extension. -/
namespace UniversalDet.Foundations.Fusion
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

theorem capture (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (big : Ordinal.omega0 < α) (l : α < κ)
    (gen : LevyGeneric M α H) (hh : H ∈ extension M g)
    (hx : X ∈ M) (f : Play (Letter X)) (hf : playZ f ∈ extension M g) (lo : η < κ) :
    ∃ γ < κ, α < γ ∧ η < γ ∧ ∃ G ∈ extension M g, LevyGeneric M γ G ∧
      G ∩ levy α = H ∧ playZ f ∈ extension M G := by
  let β := Order.succ α
  have m := w.model
  have sk := w.card
  have k := Magidor.cut m.1 sk
  have ab : α < β := lt_succ _
  have u : β < κ := (sk.2.1.limit m.1 sk.1.le).succ_lt l
  obtain ⟨S,hs,J,hj,j,ff,D,hd,s,a,d,e⟩ := residual w cnt unb l gen hh hx f hf
  have hb := small_band m.1 sk l u
  obtain ⟨γ,h,bc,t,count⟩ := column_bound m sk (k.un hs hb) u lo
  have hc := small_band m.1 sk u h
  obtain ⟨K,hk,r,_⟩ := supply w hs j hj hc (band_top _ _).1
  have b := revBase m.1 (Preserve.low (small_levy m.1 sk l))
  have v := b.zf gen
  have i := b.ground gen
  have r' : RevGen (extension (extension M H) J) (band β γ) K := by rwa [e]
  have o := Successor.generic_restrict ((revBase v hd).ground d) r'
  have z := count _ v i _ o
  have id : omegaZ ⊆ omegaZ := fun _ y => y
  obtain ⟨L,y,p,q⟩ := trade v (extension_countable cnt H) hd (i (Preserve.low hc))
    (i (Preserve.low hb)) a big ab d r' (z.adjust id
      (show D ⊆ S ∪ band α β from fun _ x => mem_union.mpr (.inl (s x))))
    (z.adjust id (show band α β ⊆ S ∪ band α β from fun _ x => mem_union.mpr (.inr x)))
  have hc' := Limit.Packing.low m.1 sk.2.1.1 h
  obtain ⟨G,x,eq,n⟩ := glue m.1 hc' ab bc gen y p
  have same : extension M G = extension (extension M J) K := by rw [n,← q,e]
  have vm := w.forcing.zf w.gen
  have z' := extension_inside vm (extension_inside vm (w.forcing.ground w.gen) hj) hk
  have g' := (revBase m.1 (levy_in m.1 hc')).generic_mem x
  rw [same] at g'
  refine ⟨_,h,ab.trans bc,t,_,z' g',x,eq,?_⟩
  rw [same]
  have j' := revBase m.1 (Preserve.low hs)
  exact (revBase (j'.zf j) (j'.ground j (Preserve.low hc))).ground r ff

end
end UniversalDet.Foundations.Fusion

import Foundations.FusionSupply

/-! Keep a prescribed small generic and a new sequence in one
bounded intermediate extension, in reverse inclusion form. -/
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

theorem enumerate (w : Founded M κ g) (hy : Y ∈ rankIn M κ)
    (hh : H ∈ extension M g) (s : H ⊆ Y) (ne : H.Nonempty) :
    ∃ u : Play (Letter Y), playZ u ∈ extension M g ∧ H = values omegaZ Y (playZ u) := by
  have v := w.forcing.zf w.gen
  have c := count_of_lists v hh s
    ((Subtower.count_below w hy).adjust (fun _ a => a : omegaZ ⊆ omegaZ) s)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨L,hl,u,d⟩ := (mem_sep.mp c).2.resolve_left (fun e => e ⟨x,hx,rfl⟩)
  obtain ⟨f,rfl⟩ := isFunc_iff_play.mp u
  let t : Play (Letter Y) := fun i => ⟨_,s (f i).property⟩
  refine ⟨t,hl,?_⟩
  ext z
  constructor
  · exact fun l => mem_sep.mpr ⟨s l,d _ l⟩
  intro h
  obtain ⟨i,hi,p⟩ := (mem_sep.mp h).2
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  exact (at_nat f n).mp p ▸ (f n).property

theorem local_pair (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (hy : Y ∈ rankIn M κ)
    (hh : H ∈ extension M g) (s : H ⊆ Y) (ne : H.Nonempty)
    (hx : X ∈ M) (f : Play (Letter X)) (hf : playZ f ∈ extension M g) :
    ∃ A ∈ rankIn M κ, (∅ : Z) ∈ A ∧ ∃ F ∈ extension M g, RevGen M A F ∧
      H ∈ extension M F ∧ playZ f ∈ extension M F := by
  have k := Magidor.cut w.model.1 w.card
  obtain ⟨u,hu,e⟩ := enumerate w hy hh s ne
  obtain ⟨T,ht,t,d⟩ := Subtower.bounded_table w.toRun unb (Preserve.low hy) u hu
  obtain ⟨L,hl,l,j⟩ := Subtower.bounded_table w.toRun unb hx f hf
  obtain ⟨Q,hq,z,_,b,r⟩ := Subtower.restricts w.toRun cnt unb (k.un ht hl)
    (fun _ a => (mem_union.mp a).elim (fun y => t y) (fun y => l y))
  have a := d _ (fun _ y => z (mem_union.mpr (.inl y))) b r
  have c := j _ (fun _ y => z (mem_union.mpr (.inr y))) b r
  have hr := Cross.subset_in (k.product hq hq) b.order.order b.order.domain
  have ha := family_mem k hq hr
  have f' := bundle_generic k hq hr b r
  have v := w.forcing.zf w.gen
  have i := w.forcing.ground w.gen
  have hG := v.intersection (w.forcing.generic_mem w.gen) (i (Preserve.low hq))
  have hF := bundle_mem v (i (Preserve.low ha)) (i (Preserve.low hr)) hG
  have y := revBase w.model.1 (Preserve.low ha)
  have q := (y.zf f').union _ (y.generic_mem f')
  rw [unbundle k hq hr b r] at q
  have sub := extension_inside (y.zf f') (y.ground f') q
  obtain ⟨p,hp⟩ := r.nonempty
  refine ⟨_,ha,family_top k ⟨_,r.cond _ hp⟩ _,_,hF,f',?_,sub c⟩
  rw [e]
  exact values_mem (y.zf f') (y.zf f').omega_mem (y.ground f' (Preserve.low hy)) (sub a)

end
end UniversalDet.Foundations.Fusion

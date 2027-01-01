import Foundations.FusionProduct

/-! Supply the extra generic over any small reverse-inclusion extension
in the tower world and combine the two without leaving that world. -/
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

theorem supply (w : Founded M κ g) (ha : A ∈ rankIn M κ) (f : RevGen M A F)
    (hf : F ∈ extension M g) (hb : B ∈ rankIn M κ) (hp : p ∈ B) :
    ∃ C ∈ extension M g, RevGen (extension M F) B C ∧ p ∈ C := by
  have m := w.model
  have v := w.forcing.zfc w.gen m.2
  have a := revBase m.1 (Preserve.low ha)
  have t := (reverse_order (Magidor.cut m.1 w.card) ha).order
  have d := revBase (a.zf f) (a.ground f (Preserve.low hb))
  apply produce v (extension_inside v.1 (w.forcing.ground w.gen) hf) d _ hp
  apply count_local w ha t a f hf
  exact rankIn_iff.mpr ⟨openSets_in d.model d.order.conditions d.order.order,
    Persist.rank_dense _ _ (w.card.2.1.limit m.1 w.card.1.le) (rankIn_iff.mp hb).2⟩

theorem small_band (m : ModelsZF M) (sk : SupercompactIn M κ)
    (l : α < κ) (r : β < κ) : band α β ∈ rankIn M κ :=
  band_mem (Magidor.cut m sk) (Magidor.ranked (Limit.Packing.low m sk.2.1.1 r) r)
    (Magidor.ranked (Limit.Packing.low m sk.2.1.1 l) l)

theorem pad (w : Founded M κ g) (ha : A ∈ rankIn M κ) (ea : (∅ : Z) ∈ A)
    (f : RevGen M A F) (hf : F ∈ extension M g) :
    ∃ S ∈ rankIn M κ, ∃ B, Split S A B ∧ Atomless B ∧
      ∃ J ∈ extension M g, RevGen M S J ∧ J ∩ A = F ∧ extension M F ⊆ extension M J := by
  let μ := Order.succ (max A.rank Ordinal.omega0)
  let β := Order.succ μ
  have m := w.model.1
  have k := Magidor.cut m w.card
  have lim := w.card.2.1.limit m w.card.1.le
  have l : μ < κ := lim.succ_lt (max_lt (rankIn_iff.mp ha).2 w.card.1)
  have r : β < κ := lim.succ_lt l
  have hb := small_band m w.card l r
  have top := (band_top μ β).1
  have s := sums_split k ha hb ea top (apart ((le_max_left A.rank Ordinal.omega0).trans_lt
    (lt_succ _)) β)
  have a := Preserve.low ha
  have b := Preserve.low hb
  obtain ⟨C,hc,c,_⟩ := supply w ha f hf hb top
  have t := sums_mem k ha hb
  have j := s.combine m a b f c
  have e := s.merge_world m (Preserve.low t) a b f c
  have d := revBase m a
  have i := revBase (d.zf f) (d.ground f b)
  refine ⟨_,t,_,s,band_atomless ((le_max_right _ _).trans_lt (lt_succ _)) (lt_succ _),
    _,?_,j,s.recover f c,by rw [e]; exact i.ground c⟩
  have y := (revBase m (Preserve.low t)).generic_mem j
  rw [e] at y
  have v := w.forcing.zf w.gen
  exact extension_inside v (extension_inside v (w.forcing.ground w.gen) hf) hc y

end
end UniversalDet.Foundations.Fusion

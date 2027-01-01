import Foundations.ApproximationBridge

/-! A sufficient specialization of the target-model part of Theorem 3.3.
The graph assertion in this file remains open. The approximation
consequence is proved for exactly the frozen interface. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Transfer Preserve

def RestrictedGraphs :=
  ∀ M : Z, ModelsZFC M → (M : Set Z).Countable → UnboundedExtendibles M →
    ∀ δ, ExtendibleIn M δ → (∃ κ < δ, ExtendibleIn M κ) →
    ∀ θ > δ, ExtendibleIn M θ → ∀ ζ : Ord, ζ.toZFSet ∈ M →
    ∀ i : Z → Z, graphOn (rankIn M θ) i ∈ M →
      Elementary (fun _ => False) (rankIn M θ) (rankIn M ζ) i → MovesPast i δ θ →
      ∀ η : Ord, η.toZFSet ∈ rankIn M θ →
        graphOn (sets (rankIn M θ) η.toZFSet) i ∈ (N (rankIn M ζ)).carrier

theorem approximation_of_graphs (h : TowerTheorem) (graphs : RestrictedGraphs) : Approximation := by
  intro M m cnt large δ ext smaller A ha subA approx
  obtain ⟨κ,kd,ek⟩ := smaller
  have sc := supercompact_of_extendible m.1 ek
  have unb := unbounded_supercompacts m.1 large
  have c := canonical_of_supply m cnt unb (h M m cnt unb)
  let W := (N M).carrier
  let B := rankIn W (A.rank+1)
  have h0 := c.ordinals _ (m.1.rankOrdinal ha) (isOrdinal_toZFSet _)
  have h1 : (A.rank+1).toZFSet ∈ W := by
    rw [Ordinal.toZFSet_add_one]
    exact c.zf.adjoin h0 h0
  have hb : B ∈ W := c.zf.rank_mem h1
  have member : A.rank.toZFSet ∈ B := ranked h0 (lt_succ _)
  have ne : B.Nonempty := ⟨_,member⟩
  have ab : A ⊆ B := fun _ k => rankIn_iff.mpr ⟨subA k,(rank_lt_of_mem k).trans (lt_succ _)⟩
  obtain ⟨θ,dt,et,bt,capture⟩ := capture_rank m.1 large ext.2.1.1 hb
  let D := rankIn M θ
  have d := Magidor.zfc m (supercompact_of_extendible m.1 et)
  have cd : (D : Set Z).Countable := cnt.mono (fun _ k => low k)
  have ds := CardinalCode.many_below m.1 unb et
  have cor := Agreement.cut h m cnt unb d ds sc (kd.trans dt)
  have bj := capture D rfl cor
  have aj : A ∈ D := rankIn_iff.mpr ⟨ha,(rank_mono ab).trans_lt (rankIn_iff.mp bt).2⟩
  have j := canonical_of_supply d cd ds (h D d cd ds)
  have all : ∀ x ∈ W, x ⊆ A → x ∈ (N D).carrier := by
    intro x hx xa
    exact j.zf.trans _ bj (rankIn_iff.mpr ⟨hx,(rank_mono xa).trans_lt (lt_succ _)⟩)
  have dd := ranked ext.2.1.1 dt
  have dj := j.ordinals _ dd (isOrdinal_toZFSet _)
  have test := local_test c.zf cor.inner j.zf dj bj approx all
  obtain ⟨C,hc,a,F,hf,f⟩ := j.surj B bj ne
  obtain ⟨η,he,eq⟩ := alphabet_eq d cd ds h a
  obtain ⟨ζ,i,hζ,hi,e,mov⟩ := ext.2.2 θ dt et.2.1.1
  let V := rankIn M ζ
  let u : Image D := ⟨V,rankIn_trans m.1.trans ζ,i,e,
    fun n => mov.1 _ ((Ordinal.natCast_lt_omega0 n).trans ext.1),mov.1 _ ext.1⟩
  have v : ModelsZFC V := Successor.target_model d u
  have vs := (CardinalCode.unbounded d.1 v.1 e).mp ds
  have cv : (V : Set Z).Countable := cnt.mono (fun _ k => low k)
  have high : θ < (i δ.toZFSet).rank :=
    (Ordinal.rank_toZFSet θ).symm.trans_lt (rank_lt_of_mem mov.2)
  have tz := high.trans (rankIn_iff.mp (e.maps dd)).2
  have cov := Agreement.cut h m cnt unb v vs sc ((kd.trans dt).trans tz)
  have l := canonical_of_supply v cv vs (h V v cv vs)
  have inc := (cor.between cov (Magidor.rise tz.le)).inner
  have graph : graphOn C i ∈ (N V).carrier := by
    rw [eq]
    exact graphs M m cnt large δ ext ⟨κ,kd,ek⟩ θ dt et ζ hζ i hi e mov η he
  exact cov.inner (bridge d.1 u v.1 j.zf l.zf inc dj aj bj ab hc hf f
    ((rankIn_iff.mp (sub D hc)).2.trans high) graph test)

end
end UniversalDet.Foundations.Berkeley

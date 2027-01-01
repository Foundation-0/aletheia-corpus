import Cover.Image
import Integration.Transfer
import Unified.Result

/-! Cover using the same two canonical rank cuts as the proof of
approximation. A cover in the target cut is reflected to the source
cut and totalized in the actual inner universe. -/
namespace UniversalDet.Stronger.Cover
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Foundations
open Foundations.Berkeley Foundations.Transfer Foundations.Preserve
variable {M D V J L W X Y K B A F Q S C G : Z} {δ θ α : Ord} {i : Z → Z}


theorem from_graphs (h : TowerTheorem) (graphs : RestrictedGraphs) (m : ModelsZFC M)
    (cnt : (M : Set Z).Countable) (large : UnboundedExtendibles M)
    (ext : ExtendibleIn M δ) (smaller : ∃ κ < δ, ExtendibleIn M κ) :
    TA.Application.Cover M (N M).carrier δ := by
  intro A ha subA small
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
  have dd := ranked ext.2.1.1 dt
  have dj := j.ordinals _ dd (isOrdinal_toZFSet _)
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
  let r := innerImage d.1 v.1 u rfl j.zf l.zf
  have exact_image := image_exact m.1 d.1 v.1 cor.full e dt mov ext.2.1.1 aj small
  have hit := image_cover d.1 u l.zf aj bt ab (sub D hc) (sub D hf) f ne (inc hc)
    (r.elem.maps bj) (r.elem.maps hc) (r.elem.maps hf) graph
    ((rankIn_iff.mp (sub D hc)).2.trans high) exact_image
  exact realize c.zf cor.inner j.zf dj bj
    (reflect d.1 u j.zf r l.zf rfl (sub D) dj bj aj hit)

/-- Cover at an extendible of W above a smaller extendible in the
very pair supporting the internal comparison results. -/
theorem proved {Ω : Cardinal.{0}} (r : Integration.Joint Ω D K W)
    (d : ExtendibleIn W δ) (s : ∃ κ < δ, ExtendibleIn W κ) :
    TA.Application.Cover W D δ := by
  rw [r.identity]
  exact from_graphs Concrete.tower_theorem (Extender.graphs Concrete.tower_theorem)
    r.zfc r.countable r.exteriorLarge d s

end
end UniversalDet.Stronger.Cover

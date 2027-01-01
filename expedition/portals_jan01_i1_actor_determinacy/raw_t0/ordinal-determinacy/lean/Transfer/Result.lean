import Transfer.Restrict
import Integration.Transfer
import Unified.Result

/-! Extendibles in the very same inner model. The bounded detection
argument uses approximation plus the proved canonical cut agreements.
It does not require the general transfer scheme or a cover assumption. -/
namespace UniversalDet.Stronger.Transfer
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Foundations Foundations.Berkeley
open Foundations.Transfer
variable {M W J L D V K B A X Y F Q R : Z} {κ δ η α β θ ζ : Ord} {i : Z → Z}

open Foundations.Preserve

theorem from_approximation (h : TowerTheorem) (w : ModelsZFC W)
    (cnt : (W : Set Z).Countable) (large : UnboundedExtendibles W)
    (hd : δ.toZFSet ∈ W) (ap : Approx.Property W (N W).carrier δ)
    (de : δ < η) (ext : ExtendibleIn W η) : ExtendibleIn (N W).carrier η := by
  let D := (N W).carrier
  have unb := unbounded_supercompacts w.1 large
  have d := canonical_of_supply w cnt unb (h W w cnt unb)
  have ord : ∀ a : Ord, a.toZFSet ∈ W → a.toZFSet ∈ D :=
    fun a ha => d.ordinals _ ha (isOrdinal_toZFSet a)
  refine ⟨ext.1,⟨ord _ ext.2.1.1,?_⟩,?_⟩
  · rintro β lt ⟨f,hf,onto⟩
    exact ext.2.1.2 β lt ⟨f,sub W hf,onto⟩
  intro α ea ha
  obtain ⟨γ,ag,eg⟩ := large α (sub W ha)
  have lim := eg.2.1.limit w.1 eg.1.le
  have r := d.zf.rank_mem (ord _ eg.2.1.1)
  obtain ⟨θ,gt,et,_,capture⟩ := capture_rank w.1 large eg.2.1.1 r
  let M := rankIn W θ
  have m := Magidor.zfc w (supercompact_of_extendible w.1 et)
  have cm : (M : Set Z).Countable := cnt.mono (fun _ k => low k)
  have ms := CardinalCode.many_below w.1 unb et
  have sc := supercompact_of_extendible w.1 ext
  have at' := ag.trans gt
  have et' := ea.trans at'
  have cor := Agreement.cut h w cnt unb m ms sc et'
  have cap := capture M rfl cor
  have j := canonical_of_supply m cm ms (h M m cm ms)
  obtain ⟨ζ,i,_,coded,e,mov⟩ := ext.2.2 θ et' et.2.1.1
  let V := rankIn W ζ
  let u : Image M := ⟨V,rankIn_trans w.1.trans ζ,i,e,
    fun n => mov.1 _ ((Ordinal.natCast_lt_omega0 n).trans ext.1),mov.1 _ ext.1⟩
  have v : ModelsZFC V := Successor.target_model m u
  have vs := (CardinalCode.unbounded m.1 v.1 e).mp ms
  have cv : (V : Set Z).Countable := cnt.mono (fun _ k => low k)
  have high : θ < (i η.toZFSet).rank :=
    (Ordinal.rank_toZFSet θ).symm.trans_lt (rank_lt_of_mem mov.2)
  have tz := high.trans (rankIn_iff.mp (e.maps (ranked ext.2.1.1 et'))).2
  have cov := Agreement.cut h w cnt unb v vs sc (et'.trans tz)
  have l := canonical_of_supply v cv vs (h V v cv vs)
  have inc := (cor.between cov (Magidor.rise tz.le)).inner
  have el := (innerImage m.1 v.1 u rfl j.zf l.zf).elem
  obtain ⟨β,b,g,t,p⟩ := restrict w.1 d.zf (sub W) m.1 v.1 j.zf l.zf
    (sub M) (sub V) cor.inner cov.inner inc ap (ord _ hd) ha cap lim de ea ag at'
    ext.1 coded e el mov
  exact ⟨β,i,b,g,t,p⟩

/-- Transfer above the approximation gap in the joint witness. -/
theorem proved {Ω : Cardinal.{0}} (r : Integration.Joint Ω D K W)
    (d : ExtendibleIn W δ) (s : ∃ κ < δ, ExtendibleIn W κ) :
    ∀ η > δ, ExtendibleIn W η → ExtendibleIn D η := by
  have a := r.approx d s
  rw [r.identity] at a ⊢
  exact fun _ => from_approximation Concrete.tower_theorem r.zfc r.countable r.exteriorLarge d.2.1.1 a

/-- Unboundedness is inherited at the same pair, by transferring
a member of the exterior tail above each internal bound. -/
theorem unbounded {Ω : Cardinal.{0}} (r : Integration.Joint Ω D K W)
    (d : ExtendibleIn W δ) (s : ∃ κ < δ, ExtendibleIn W κ) :
    UnboundedExtendibles D := by
  intro α a
  have h : (max α δ).toZFSet ∈ W := by
    rcases le_total α δ with k|k
    · rw [max_eq_right k]
      exact d.2.1.1
    · rw [max_eq_left k]
      exact r.inner.sub a
  obtain ⟨η,k,p⟩ := r.exteriorLarge _ h
  exact ⟨η,(le_max_left _ _).trans_lt k,proved r d s η ((le_max_right _ _).trans_lt k) p⟩

end
end UniversalDet.Stronger.Transfer

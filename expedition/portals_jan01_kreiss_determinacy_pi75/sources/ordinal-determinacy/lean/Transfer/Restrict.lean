import Transfer.Graph
import Foundations.InternalLift

/-! A rank embedding whose inner restriction maps between two
canonical cuts gives an extendibility witness in D. -/
namespace UniversalDet.Stronger.Transfer
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Foundations Foundations.Berkeley
open Foundations.Transfer
variable {M W J L D V K B A X Y F Q R : Z} {κ δ η α β θ ζ : Ord} {i : Z → Z}

open Foundations.Preserve

theorem restrict {γ : Ord} (w : ModelsZF W) (d : ModelsZF D) (dw : D ⊆ W)
    (m : ModelsZF (rankIn W θ)) (v : ModelsZF (rankIn W ζ))
    (j : ModelsZF J) (l : ModelsZF L)
    (jm : J ⊆ rankIn W θ) (lv : L ⊆ rankIn W ζ) (jd : J ⊆ D) (ld : L ⊆ D)
    (jl : J ⊆ L) (ap : Approx.Property W D δ) (hd : δ.toZFSet ∈ D)
    (ha : α.toZFSet ∈ D) (cap : rankIn D γ ∈ J) (lim : IsSuccLimit γ)
    (de : δ < η) (ea : η < α) (ag : α < γ) (at' : α < θ)
    (big : Ordinal.omega0 < η)
    (coded : graphOn (rankIn W θ) i ∈ W)
    (e : Elementary (fun _ => False) (rankIn W θ) (rankIn W ζ) i)
    (el : Elementary (fun _ => False) J L i)
    (mov : MovesPast i η θ) :
    ∃ β : Ord, β.toZFSet ∈ D ∧ graphOn (rankIn D α) i ∈ D ∧
      Elementary (fun _ => False) (rankIn D α) (rankIn D β) i ∧ MovesPast i η α := by
  have dg := de.trans (ea.trans ag)
  have dj := j.trans _ cap (ranked hd dg)
  have aj := j.trans _ cap (ranked ha ag)
  have r := d.rank_mem ha
  have pad := (rankIn_le D α).trans_lt ag
  have bj := j.trans _ cap (rankIn_iff.mpr ⟨r,pad⟩)
  have test := trace d (fun _ h => low h) ap hd r jd j.trans cap lim dg pad
    (M := rankIn W θ)
  let u : Image (rankIn W θ) := ⟨rankIn W ζ,v.trans,i,e,
    fun n => mov.1 _ ((Ordinal.natCast_lt_omega0 n).trans big),mov.1 _ big⟩
  let p : Image J := ⟨L,l.trans,i,el,u.nat,u.omega⟩
  have target : Local (rankIn W ζ) L (i δ.toZFSet).rank (i (rankIn D α)) :=
    move m u j p l rfl jm dj bj test
  have initial := rank_trace jd j.trans cap ag.le
  have image := map_rankIn el j l.trans aj
  rw [initial] at image
  rw [mov.1 _ de,Ordinal.rank_toZFSet,image] at target
  have hl := el.maps bj
  rw [image] at hl
  have small : rankIn D δ ⊆ L := by
    intro x h
    obtain ⟨a,b⟩ := rankIn_iff.mp h
    exact jl (j.trans _ cap (rankIn_iff.mpr ⟨a,b.trans dg⟩))
  have eq := full d l ld small hl target lv dw
  have elementary := rank_restrict el j l.trans aj
  rw [initial,eq] at elementary
  have fixed := fixes m v e (ea.trans at') mov.1
  refine ⟨_,ld (l.rankOrdinal (el.maps aj)),?_,elementary,mov.1,?_⟩
  · exact graph w d j l jm jd ld dw ap hd cap lim dg r pad coded el
      (fun _ h t => fixed _ h (t.trans de))
  have he : η.toZFSet ∈ J := j.trans _ cap (ranked
    (d.trans _ ha (Ordinal.toZFSet_mem_toZFSet_iff.mpr ea)) (ea.trans ag))
  have o := maps_ordinal el j.trans l.trans he (isOrdinal_toZFSet η)
  exact o.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr at') mov.2

end
end UniversalDet.Stronger.Transfer

import Foundations.DrawImage

/-! Isolate the calculation at the tower seeds from the proof by
homogeneity. The same bound must work at all tower indices. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}

def ActionAt (D : Z) (s : OrdinaryTower V κ) (i : Z → Z) (C : Z) :=
  ∃ X ∈ D, ∀ k, Acts D (rankIn V κ) X i ((s.images k).map C)
    ((s.images k).map (graphOn C i))

theorem level_eq (l : κ < ζ) : rankIn (rankIn M ζ) κ = rankIn M κ := by
  ext z
  rw [rankIn_iff,rankIn_iff,rankIn_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans l⟩,h.2⟩⟩

theorem action_name {s : OrdinaryTower (rankIn M ζ) κ} {H : s.Index → Z}
    (m : ModelsZF M) (d : ModelsZF (rankIn M θ)) (v : ModelsZF (rankIn M ζ))
    (sc : SupercompactIn (rankIn M ζ) κ) (tz : θ < ζ) (kd : κ < δ)
    (e : Elementary (fun _ => False) (rankIn M θ) (rankIn M ζ) i)
    (tag : Tagged M (fun _ => ∅) (fun _ => False) δ θ ζ i)
    (hg : graphOn (rankIn M θ) i ∈ M)
    (h : Compares s H) (c : Named s H C) (act : ActionAt (rankIn M θ) s i C) :
    Named s H (graphOn C i) := by
  let D := rankIn M θ
  let V := rankIn M ζ
  let K := rankIn V κ
  have sub : D ⊆ V := Magidor.rise tz.le
  have full : Agreement.ClosedUnderSubsets D V :=
    fun _ hx _ ha k => Agreement.closed _ hx _ (low ha) k
  have hk : K ∈ D := rankIn_iff.mpr ⟨low (v.rank_mem sc.2.1.1),
    (rankIn_le _ _).trans_lt (kd.trans tag.src)⟩
  have sm : SmallColumns D V K i := by
    unfold K V
    rw [level_eq (kd.trans (tag.src.trans tz))]
    exact columns_small tag kd
  obtain ⟨X,hx,a⟩ := act
  let u : Image D := ⟨_,v.trans,i,e,
    fun n => tag.jump.1 _ ((Ordinal.natCast_lt_omega0 n).trans tag.big),tag.jump.1 _ tag.big⟩
  have ht : tables D K X ∈ D := d.power _ (d.product hk hx)
  have hf := restriction_mem m d v tz u hg rfl ht
  exact draw_named v sc h (sub hk) (sub hx) (e.maps hx) hf c
    (fun k => draws v sc (h k).1 sub full d e hk sm hx (c.inside k) (a k))

end
end UniversalDet.Foundations.Extender

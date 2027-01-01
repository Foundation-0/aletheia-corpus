import Foundations.ReadChart

/-! Build a common bound and its image with matching internal charts. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}
variable {K P Q T S X' a : Z}
open GHCode
variable {w E z : Z} {ι : Type}

theorem two_grids (h : TowerTheorem) (d : ModelsZFC D) (v : ModelsZFC V)
    (cnt : (V : Set Z).Countable) (ds : UnboundedSupercompacts D)
    (sub : D ⊆ V) (full : Agreement.ClosedUnderSubsets D V)
    (sd : SupercompactIn D κ) (sv : SupercompactIn V κ) (hk : rankIn V κ ∈ D)
    (e : Elementary (fun _ => False) D V i) (sm : SmallColumns D V (rankIn V κ) i)
    (inv : InvarianceAt s) (hy : Y ∈ D) (o : Y.IsOrdinal) (ne : Y.Nonempty) :
    ∃ B R X, Grid D κ Y B R X s ∧ Grid V κ (i Y) (i B) (i R) (i X) s := by
  have cd : (D : Set Z).Countable := cnt.mono (fun _ k => sub k)
  obtain ⟨u,p⟩ := h D d cd ds κ sd
  have lim := sd.2.1.limit d.1 sd.1.le
  let b := GHCode.board u d cd lim hy o ne
  let c : Board D Y κ V := ⟨d.1,v,cnt,sub,Agreement.old d.1 full,lim,hy,o,ne,s⟩
  have low : ∀ Z' ∈ V, Z'.rank < κ → Z' ∈ D :=
    fun _ a k => d.1.trans _ hk (rankIn_iff.mpr ⟨a,k⟩)
  have kd : rankIn D κ = rankIn V κ := by
    ext z
    rw [rankIn_iff,rankIn_iff]
    exact ⟨fun a => ⟨sub a.1,a.2⟩,fun a => ⟨low _ a.1 a.2,a.2⟩⟩
  have x := p.2.1 _ hy o
  have y := inv.2.1 _ (sub hy) o
  obtain ⟨B,hb,R,hr,X,hx,a⟩ := chart_exists b sd.2.1.1 p.1.reps x
  have g := grid_of_chart b c full p.1.reps inv.1.reps sd.2.1.1 low x y hb hr hx a
  have av := a.move d.1 v.1 e sm sv kd hy hb hr hx
  have oi := maps_ordinal e d.1.trans v.1.trans hy o
  obtain ⟨z,hz⟩ := ne
  have w : (i Y).Nonempty := ⟨_,(e.mem (d.1.trans _ hy hz) hy).mp hz⟩
  let b' := GHCode.board s v cnt lim (e.maps hy) oi w
  have l := inv.2.1 _ (e.maps hy) oi
  exact ⟨_,_,_,g,grid_of_chart b' b' (fun _ _ _ k _ => k)
    inv.1.reps inv.1.reps sv.2.1.1 (fun _ k _ => k) l l (e.maps hb) (e.maps hr) (e.maps hx) av⟩

end
end UniversalDet.Foundations.Extender

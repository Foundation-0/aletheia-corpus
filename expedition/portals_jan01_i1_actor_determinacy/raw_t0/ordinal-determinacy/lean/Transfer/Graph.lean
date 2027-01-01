import Transfer.Cut

/-! Restrict the ground graph via small tests internal to D.
Only a projection of a small test needs to be in the source cut. -/
namespace UniversalDet.Stronger.Transfer
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Foundations Foundations.Berkeley
open Foundations.Transfer
variable {M W J L D V K B A X Y F Q R : Z} {κ δ η α β θ ζ : Ord} {i : Z → Z}


theorem graph (w : ModelsZF W) (d : ModelsZF D) (j : ModelsZF J) (l : ModelsZF L)
    (jm : J ⊆ M) (jd : J ⊆ D) (ld : L ⊆ D)
    (dw : D ⊆ W) (ap : Approx.Property W D δ) (hd : δ.toZFSet ∈ D)
    (cap : rankIn D θ ∈ J) (lim : IsSuccLimit θ) (lt : δ < θ)
    (hb : B ∈ D) (pad : B.rank < θ) (coded : graphOn M i ∈ W)
    (e : Elementary (fun _ => False) J L i) (fix : ∀ x ∈ W, x.rank < δ → i x = x) :
    graphOn B i ∈ D := by
  have bj := j.trans _ cap (rankIn_iff.mpr ⟨hb,pad⟩)
  apply ap _ (w.restrictGraph coded (dw hb) (fun _ k => jm (j.trans _ bj k)))
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp hp
    exact d.ordered (d.trans _ hb hx) (ld (e.maps (j.trans _ bj hx)))
  rintro σ hσ ⟨β,hβ,f,hf,onto⟩
  have r := d.rank_mem (d.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ))
  let v := Approx.projection D (rankIn D β) B f
  have hv : v ∈ D := Approx.projection_internal d r hb hf
  have h : v ⊆ prod (rankIn D β) B := by
    unfold v Approx.projection filterPairs
    exact sep_subset
  have bound := (rank_mono h).trans_lt
    (rank_prod_lt lim ((rankIn_le D β).trans_lt (hβ.trans lt)) pad)
  have src : v ∈ J := j.trans _ cap (rankIn_iff.mpr ⟨hv,bound⟩)
  have small : ∀ x ∈ rankIn D β, i x = x := by
    intro x hx
    obtain ⟨xd,t⟩ := rankIn_iff.mp hx
    exact fix _ (dw xd) (t.trans hβ)
  rw [Approx.read_eq d j.trans l.trans e small hσ onto src]
  exact Approx.read_internal d hσ r (jd src) (ld (e.maps src))

end
end UniversalDet.Stronger.Transfer

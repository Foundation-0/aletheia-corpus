import Foundations.FixedRecord

/-! Recover the restricted graph in the canonical target model from
a uniform definition of its tower images in comparison collapses. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}

theorem restriction_mem (m : ModelsZF M) (d : ModelsZF (rankIn M θ))
    (v : ModelsZF (rankIn M ζ)) (tz : θ < ζ) (u : Image (rankIn M θ))
    (hg : graphOn (rankIn M θ) u.map ∈ M) (eq : u.target = rankIn M ζ)
    (hc : C ∈ rankIn M θ) : graphOn C u.map ∈ rankIn M ζ := by
  have hv := Magidor.rise tz.le hc
  have hi := u.elem.maps hc
  rw [eq] at hi
  exact Agreement.closed _ (v.product hv hi) _
    (m.restrictGraph hg (low hc) (d.trans _ hc)) (Transfer.graph_fn d u hc).1

theorem of_named (theory : TowerTheorem) (e : Tagged M (fun _ => ∅) (fun _ => False) δ θ ζ i)
    (v : ModelsZFC V) (cnt : (V : Set Z).Countable) (vs : UnboundedSupercompacts V)
    (vm : V ⊆ M) (sc : SupercompactIn V κ) (r : RepresentsAll s)
    (ord : ∀ a ∈ V, a.IsOrdinal → Fixed s a) (h : Compares s H)
    (he : η.toZFSet ∈ V) (eq : C = sets V η.toZFSet) (pad : C.rank < θ)
    (image : i C ∈ (N V).carrier) (hg : graphOn C i ∈ V) (g : Named s H (graphOn C i)) :
    graphOn C i ∈ (N V).carrier := by
  have supply := theory _ v cnt vs
  have b := canonical_of_supply v cnt vs supply
  have old : OldPlays (N V).carrier V :=
    fun _ hx p hp => b.closed (fun n => (p n).val) hp (fun n => b.zf.trans _ hx (p n).property)
  have alg : Algebra (N V).carrier η.toZFSet C := by
    rw [eq]
    exact algebra_at v cnt vs supply.hereditary sc s r ord
      (fun k => ⟨_,(h k).1,(h k).2⟩) η
  have hc : C ∈ (N V).carrier := eq.symm ▸ sets_mem v.1 he
  exact recover e v.1 b.zf (Berkeley.sub _) vm old (measures v cnt vs theory)
    (b.ordinals _ he (isOrdinal_toZFSet _)) hc alg pad image hg
    (records v cnt vs supply.hereditary sc r ord h hc hg g)

end
end UniversalDet.Foundations.Extender

import Foundations.ClosedProjection
import Foundations.OneInput

/-! Reassemble the frozen diagonal argument at its actual final
world, after unbounded extendibles have already been obtained. -/
namespace UniversalDet.Foundations.Closed
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Limit Construction
variable {M D W E X A P R : Z} {δ K : Ord} {Ω : Cardinal.{0}}
  {g : Ord → Ord} {L : Language}

theorem allGames {A : Z} {D : Ord → Z} {θ κ : Ord} (h : DiagonalStage A D g θ κ W)
    (large : UnboundedExtendibles W) (cnt : (W : Set Z).Countable)
    (trees : ∀ δ, ExtendibleIn W δ → HasPairs (D (κ+1)) W (Collapsed W δ)) :
    AllGroundGames (D κ) W := by
  intro X hx ne B b
  have i := h.inclusion hx
  obtain ⟨δ,lt,hd⟩ := large X.rank (h.model.1.rankOrdinal i)
  obtain ⟨E,he⟩ := collapse_exists h.model cnt hd.2.1.1
  have p := h.pairs (fun _ e => ⟨e.1.1,e.2.1⟩) (trees δ hd)
  exact win h.model large hd i ne lt he (p X hx ne B b)

theorem witness (c : PresentedFrame restoration (chain Ω L) g Ω.ord K P R)
    {B : Ord → Prop} (u : c.Supported B)
    (h : Search.Code.Source (extension (c.D c.κ) c.G) (Successor.next restoration L (c.D c.κ))) :
    Witness (c.D c.κ) (extension (c.D c.κ) c.G) := by
  rw [← next_hull c (following K)] at h
  have cnt := c.collapse.stage_count c.frame.bound
  have count := extension_countable cnt c.G
  have m := u.model
  have large := u.extendibles
  have v := c.presented
  have old := v.old u.basis.dc u.cuts
  have q := c.frame.diagonal v.sub old m
  have games := allGames q large count (h.pairs m count large)
  refine ⟨⟨m,large,universal_of_capture (fun _ => v.ordinals) ?_ games⟩,
    u.basis.model,u.basis.dc,v.sub,fun _ => v.ordinals,old,games,?_,_,_,_,_,cnt,v,u.cuts,rfl⟩
  · intro lam hl _ A ha od
    exact payoff_capture m.1 u.basis.model v.sub (fun _ => v.ordinals) old
      (v.reflect u.cuts) (v.ordinals hl) ha od
  intro A S t ord ht
  have b : Forcing.Base (extension (c.D c.κ) c.G) A S := ⟨m.1,ord⟩
  apply q.pairs _ (h.pairs_order m count large ord ht (fun _ k => k))
  rintro E ⟨G,gen,ev⟩
  rw [Small.extension_eq ev]
  exact ⟨b.zf gen,b.ground gen⟩

end
end UniversalDet.Foundations.Closed

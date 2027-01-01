import UniversalDet.ForcingZFC
import UniversalDet.CofinalCuts
import UniversalDet.SearchNeeman
import UniversalDet.LimitPresented
/-! A single actual union model, from the restoration and the
canonical-model pair construction. No arbitrary choice of a universe of
strategies or an extension for a possibly new play remains. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Search.Code Iteration
variable {D : Ord → Z} {d : Ord → Ord} {θ κ : Ord} {s : Presentation}
  {U G P R M : Z}

theorem collapse_exists (m : ModelsZFC M) (c : (M : Set Z).Countable)
    {δ : Ord} (h : δ.toZFSet ∈ M) : ∃ E, Collapsed M δ E := by
  obtain ⟨g,hg⟩ := collapse_generic m.1 c h
  have b : Base M (Collapse.neeman δ) (Collapse.reverse (Collapse.neeman δ)) :=
    ⟨m.1,Collapse.reverse_order m.1 (Collapse.neeman_in m.1 h)⟩
  have gen := Collapse.reverse_generic (fun _ => Collapse.neeman_mem) hg
  exact ⟨extension M g,b.zfc gen m.2,b.ground gen,g,hg,val g,
    (valuation_iff m.1.trans).mpr (eval_extension _ _)⟩

theorem restored (N : NeemanAtExtendibles) (f : Limit.Frame θ D d κ)
    (cnt : (D κ : Set Z).Countable) (u : Presented s U (D κ) G P R)
    (dc : DC (D κ)) (cuts : CofinalCuts s (D κ) G P R)
    (large : UnboundedExtendibles (extension (D κ) G))
    (trees : ∀ δ : Ord, ExtendibleIn (extension (D κ) G) δ →
      HasPairs (D (κ+1)) (extension (D κ) G) (Collapsed (extension (D κ) G) δ)) :
    FinalWorld (extension (D κ) G) := by
  have m := u.model cuts
  have stage := f.diagonal u.sub (u.old dc cuts) m
  exact diagonal stage N large (fun _ hd =>
    collapse_exists m (extension_countable cnt G) hd.2.1.1) trees
    (fun a ha => (f.tower.ords _ f.bound a).mpr (u.ordinals ha)) (u.reflect cuts)

/-- The input generic, height, all stages and the chosen critical point
must come from the same hull. -/
theorem from_frame {E : Ord → Z} {a : Ord → Ord} {Θ K : Ord}
    (N : NeemanAtExtendibles) (c : Limit.PresentedFrame s E a Θ K P R)
    (dc : DC (c.D c.κ))
    (cuts : CofinalCuts s (c.D c.κ) c.G c.carrier c.relation)
    (large : UnboundedExtendibles (extension (c.D c.κ) c.G))
    (trees : ∀ δ : Ord, ExtendibleIn (extension (c.D c.κ) c.G) δ →
      HasPairs (c.D (c.κ+1)) (extension (c.D c.κ) c.G) (Collapsed (extension (c.D c.κ) c.G) δ)) :
    ∃ W : Z, FinalWorld W :=
  ⟨_,restored N c.frame (c.collapse.stage_count c.frame.bound) c.presented dc cuts large trees⟩

end
end UniversalDet.Forcing

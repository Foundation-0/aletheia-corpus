import Category.Play
namespace UniversalDet.Stronger.Category
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Classical
variable {D F G p q i j k n c x y z A B : Z}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- A two-real category game. Each natural prescribes two finite prefixes.
The first move reaching a bit decides it. On an opponent turn choose the
least move extending the desired pair far enough and compatible with the
next reply. This is an internal strategy and works off coded meager sets. -/
theorem decision (m : ModelsZF D) (ad : AD D) (P : Z → Z → Prop)
    (h : Boundary.Rel D (fun v : Fin 2 → Z => P (v 0) (v 1))) :
    (∃ n ∈ omegaZ, ∃ x ∈ Cantor D, ∃ y ∈ Cantor D,
      Often D n x fun u => Often D n y fun v => P u v) ∨
    (Often D (natZ 0) ∅ fun u => Often D (natZ 0) ∅ fun v => ¬ P v u) := by
  rcases ad _ (payoff m h) with ⟨s,hs,win⟩|⟨s,hs,win⟩
  · let c := (s []).val
    have hc : c ∈ omegaZ := (s []).property
    obtain ⟨A,a,t⟩ := sections m (fun i => Available D (strategyZ s) (history D i))
      (available_rel m hs ((history_fn m).use (Tm.var 0)) (Tm.var 1) (Tm.var 2))
      (fun _ => dense m _) (width D c) (sample D c) (other D c)
    refine .inl ⟨_,hd_mem m hc,_,sample_mem m hc,_,other_mem m hc,_,a,?_⟩
    intro x hx u d
    obtain ⟨B,b,l⟩ := t x hx u d
    exact ⟨_,b,fun y hy v r => in_wins m s hs win hx hy u v (l y hy v r)⟩
  obtain ⟨A,a,t⟩ := sections m (fun i x y => Available D (strategyZ s) (history D i) y x)
    (available_rel m hs ((history_fn m).use (Tm.var 0)) (Tm.var 2) (Tm.var 1))
    (fun _ hi => exchange (dense m _ hi)) (natZ 0) ∅ ∅
  refine .inr ⟨_,a,?_⟩
  intro y hy u d
  obtain ⟨B,b,l⟩ := t y hy u d
  exact ⟨_,b,fun x hx v r => out_wins m s hs win hx hy (l x hx v r)⟩

end
end UniversalDet.Stronger.Category

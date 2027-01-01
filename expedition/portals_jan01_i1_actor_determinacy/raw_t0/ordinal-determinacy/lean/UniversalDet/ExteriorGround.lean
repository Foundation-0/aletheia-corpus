import UniversalDet.ExteriorLinks

/-!
# Consequences for the initial model

Each chosen critical ordinal has a supply cofinal in the entire source
height. Restriction to an arbitrary intermediate rank supplies the exact
witness for extendibility. Countable closure is transferred relative to
the initial model, without requiring any external countable closure of
the collapsed ground.
-/
namespace UniversalDet.Exterior
noncomputable section
open ZFSet Limit Forcing
variable {Ω : Cardinal.{0}} {E D : Ord → Z} {g d : Ord → Ord} {M N T : Z}
    {θ Θ K κ : Ord} {π : Z → Z} {B : Ord → Prop}

theorem unbounded (t : Tower θ D d) (h : RankLinks θ (D 0) B) :
    UnboundedExtendibles (D 0) := by
  have m := t.zf t.lim.pos
  have ord := t.ords _ t.lim.pos
  intro a ha
  obtain ⟨δ,lt,δt,_,high⟩ := h a ((ord _).mpr ha)
  obtain ⟨b,_,i,j,db,bi,ij,jt,_,_,_,l,w⟩ := high _ δt
  have wide : LiftedWitness (D 0) δ b :=
    ⟨j,l,(ord _).mp jt,w.graph,w.critical.elem,w.critical.fixed,
      by rw [w.height]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr bi⟩
  have card := wide.cardinal m ((ord _).mp ((bi.trans ij).trans jt)) db
    w.critical.source w.leftCut
  refine ⟨δ,lt,card.1,card.2,?_⟩
  intro η _ hη
  obtain ⟨x,ηx,y,z,_,xy,_,_,_,_,_,q,u⟩ := high η ((ord _).mpr hη)
  exact Iteration.restrict_witness m u.critical.source
    (rankIn_iff.mpr ⟨hη,(Ordinal.rank_toZFSet _).trans_lt ηx⟩) u.graph u.critical.elem
    ⟨u.critical.fixed,by rw [u.height]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (ηx.trans xy)⟩

theorem zfc (c : Collapse M N π θ Ω.ord D E d g T) (v : Vopenka Ω)
    (start : E 0 = vonNeumann Ω.ord) : ModelsZFC (D 0) := by
  have h : ModelsZFC (E 0) := start.symm ▸ base_zfc v.1
  have m := c.zf c.limit.pos
  exact ⟨m,(c.ground.choice m h.1).mpr h.2⟩

theorem old (c : Collapse M N π θ Ω.ord D E d g T) (r : Ready Ω E K)
    (lt : κ < θ) (eq : up π κ = K) : OldPlays (D κ) (D 0) := by
  have code : Expressible (fun _ (v : Fin 3 → Z) =>
      ∀ X ∈ v 0, ∀ f ∈ v 1, IsFunc (v 2) X f → f ∈ v 0) := by firstOrder
  let v := ![D κ,D 0,omegaZ]
  have hv : InModel M v := by
    intro i; fin_cases i
    · exact c.inside _ lt
    · exact c.inside _ c.limit.pos
    · exact c.omega
  have s := r.stage _ le_rfl
  have h : ∀ X ∈ π (D κ), ∀ f ∈ π (D 0), IsFunc (π omegaZ) X f → f ∈ π (D κ) := by
    rw [c.fix,c.stage _ lt,eq]
    intro X hx f _ hf
    obtain ⟨x,rfl⟩ := isFunc_iff_play.mp hf
    exact s.closed _ (fun n => s.model.trans _ hx (x n).property)
  intro X hx x hX
  exact (code.transfer c.elem c.left c.right v hv).mpr h _ hx _ hX (play_isFunc x)

end
end UniversalDet.Exterior

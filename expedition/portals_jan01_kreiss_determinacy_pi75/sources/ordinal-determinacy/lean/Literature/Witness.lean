import Literature.Selection
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback

variable {p : Z → Z → Prop}

theorem witness (h : Source D I U P G) (u : Uniform D U P) (c : Collect D U P)
    (hp : Pred₂ D p) :
    (∃ w : Unary D, AE G fun x => p x (w x)) ↔ AE G fun x => ∃ y ∈ D, p x y := by
  have m := h.zf
  have b := h.base
  have d := h.old
  constructor
  · rintro ⟨w,A,a,k⟩
    exact ⟨_,a,fun x t => ⟨_,w.code.val (m.trans _ (h.parts a).1 t),k _ t⟩⟩
  rintro ⟨A,a,q⟩
  let E := (pos D U P).sep fun B =>
    (∃ F ∈ D, ∀ x ∈ B, p x (ev F x)) ∨ ∀ x ∈ B, ¬ ∃ y ∈ D, p x y
  have defn : E ∈ D := by
    apply Rel.sep m (pos_old m b.internal d)
    apply Rel.disj
    · apply Rel.ex
      apply Rel.ball m (by model)
      apply applyRel hp <;> model
    apply Rel.ball m (by model)
    apply Rel.neg
    apply Rel.ex
    exact hp.use
  have dense : Search.Code.Dense (fun x => x ∈ pos D U P) (fun a b => a ⊆ b) E := by
    refine ⟨fun _ s => (mem_sep.mp s).1,?_,?_⟩
    · intro B y
      let X := B.sep fun x => ∃ z ∈ D, p x z
      have k := mem_powers.mp (mem_sep.mp y).1
      have old : X ∈ D := Rel.sep m k.1 (Rel.ex hp)
      have op : X ∈ powers D (Cantor D) :=
        mem_powers.mpr ⟨old,fun _ t => k.2 (mem_sep.mp t).1⟩
      by_cases z : im X (ev P) ∈ U
      · obtain ⟨C,r,l,F,f,w⟩ := select_partial m u c (mem_sep.mpr ⟨op,z⟩) hp
          (fun _ t => (mem_sep.mp t).2)
        exact ⟨_,mem_sep.mpr ⟨r,.inl ⟨_,f,w⟩⟩,fun _ t => (mem_sep.mp (l t)).1⟩
      have l : im X (ev P) ∈ powers D I := by
        refine mem_powers.mpr ⟨im_mem m old (by model),?_⟩
        intro i j
        obtain ⟨_,t,rfl⟩ := im_iff.mp j
        exact value h.fn ((mem_powers.mp op).2 t)
      obtain ⟨C,r,s,k⟩ := refine m b d y ((b.decides _ l).resolve_left z)
      exact ⟨_,mem_sep.mpr ⟨r,.inr fun x t e => (mem_sdiff.mp (k _ t)).2
        (im_iff.mpr ⟨x,mem_sep.mpr ⟨s t,e⟩,rfl⟩)⟩,s⟩
    intro B r C y s
    refine mem_sep.mpr ⟨y,?_⟩
    rcases (mem_sep.mp r).2 with ⟨F,v,t⟩|t
    · exact .inl ⟨_,v,fun _ e => t _ (s e)⟩
    exact .inr fun _ e => t _ (s e)
  obtain ⟨B,r,v⟩ := h.gen.meet E defn dense
  obtain ⟨_,i,j⟩ := h.both a r
  obtain ⟨F,k,l⟩ := (mem_sep.mp v).2.resolve_right fun e => e _ j (q _ i)
  exact ⟨⟨ev F,by model⟩,_,r,l⟩

end Pullback

end
end UniversalDet.Literature

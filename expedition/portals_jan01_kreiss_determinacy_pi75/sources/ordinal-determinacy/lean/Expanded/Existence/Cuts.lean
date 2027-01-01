import Expanded.Existence.Values

/-! Compute the collapse of constants, the identity and cut classes.
Normality controls every predecessor, even those represented by
internal functions of arbitrary range. -/
namespace UniversalDet.Expanded.Collapse
noncomputable section
open ZFSet TA Boundary
variable {W I V A x : Z}

def constant (v : OrdNormal W I V) (h : x ∈ W) : Point v :=
  pt v (Unary.ground h)

def cut (m : ModelsZF W) (v : OrdNormal W I V) (h : A ∈ powers W I) : Point v :=
  pt v ⟨fun i => A ∩ i,by have a := (mem_powers.mp h).1; model⟩

def identity (v : OrdNormal W I V) : Point v := pt v ⟨id,Tm.var ()⟩

/-- The predecessors of a cut are exactly the corresponding constants. -/
theorem predecessors (m : ModelsZF W) (v : OrdNormal W I V)
    (h : A ∈ powers W I) (p : Point v) :
    below v p (cut m v h) ↔
      ∃ x, ∃ k : x ∈ A, p = constant v (m.trans _ (mem_powers.mp h).1 k) := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective p
  have u := v.toIsMeasure
  change AE V (fun i => a i ∈ A ∩ i) ↔ _
  constructor
  · intro b
    obtain ⟨x,_,d⟩ := pressing m v a (b.mono u (fun _ _ e => (mem_inter.mp e).2))
    obtain ⟨i,_,t,r⟩ := (b.and u d).get u
    have k : x ∈ A := r ▸ (mem_inter.mp t).1
    exact ⟨x,k,(point_eq v a _).mpr d⟩
  rintro ⟨x,k,e⟩
  have d : AE V (fun i => a i = x) := (point_eq v a _).mp e
  have b : AE V (fun i => x ∈ i) := AE.of_sep (v.tails x ((mem_powers.mp h).2 k))
  exact (d.and u b).mono u (fun _ _ t => mem_inter.mpr ⟨t.1.symm ▸ k,t.1.symm ▸ t.2⟩)

theorem constant_value (m : ModelsZF W) (o : I.IsOrdinal) (v : OrdNormal W I V)
    (hx : x ∈ I) :
    Value v (constant v (m.trans _ (dom v.toIsMeasure) hx)) x := by
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    have a := m.trans _ (dom v.toIsMeasure) hx
    have h : x ∈ powers W I := mem_powers.mpr ⟨a,o.subset_of_mem hx⟩
    have eq : constant v a = cut m v h := by
      apply (point_eq v _ _).mpr
      refine (AE.of_sep (v.tails _ hx)).mono v.toIsMeasure ?_
      intro i hi e
      change x = x ∩ i
      ext z
      rw [mem_inter]
      exact ⟨fun b => ⟨b,(o.mem hi).mem_trans b e⟩,And.left⟩
    rw [eq,Value]
    constructor
    · intro p y
      obtain ⟨z,t,rfl⟩ := (predecessors m v h p).mp y
      exact ⟨_,t,ih _ t (o.mem_trans t hx)⟩
    intro z t
    exact ⟨_,(predecessors m v h _).mpr ⟨_,t,rfl⟩,ih _ t (o.mem_trans t hx)⟩

theorem cut_value (m : ModelsZF W) (o : I.IsOrdinal) (v : OrdNormal W I V)
    (h : A ∈ powers W I) : Value v (cut m v h) A := by
  rw [Value]
  constructor
  · intro p y
    obtain ⟨z,t,rfl⟩ := (predecessors m v h p).mp y
    exact ⟨_,t,constant_value m o v ((mem_powers.mp h).2 t)⟩
  intro z t
  exact ⟨_,(predecessors m v h _).mpr ⟨_,t,rfl⟩,constant_value m o v ((mem_powers.mp h).2 t)⟩

theorem identity_value (m : ModelsZF W) (o : I.IsOrdinal) (v : OrdNormal W I V) :
    Value v (identity v) I := by
  have h : I ∈ powers W I := mem_powers.mpr ⟨dom v.toIsMeasure,fun _ y => y⟩
  have eq : identity v = cut m v h := by
    apply (point_eq v _ _).mpr
    apply AE.of_all v.toIsMeasure
    intro i hi
    change i = I ∩ i
    ext z
    rw [mem_inter]
    exact ⟨fun t => ⟨o.mem_trans t hi,t⟩,And.right⟩
  exact eq.symm ▸ cut_value m o v h

end
end UniversalDet.Expanded.Collapse

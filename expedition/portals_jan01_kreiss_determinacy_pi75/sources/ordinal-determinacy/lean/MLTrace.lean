import Integration.Model

/-! Absorption and normality of the exact trace on the canonical algebra.
    W and D are the worlds of the pinned joint construction. -/
namespace UniversalDet.MitchellChoice
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {W D K I U V F : Z} {κ : Ord} {Ω : Cardinal.{0}}

theorem restrictUltra (m : ModelsZF D) (sub : D ⊆ W) (old : OldPlays D W)
    (hi : I ∈ D) (u : IsMeasure W I U) :
    Ultra W I (powers D I) (U ∩ powers D I) where
  onAlgebra := fun _ h => (mem_inter.mp h).2
  unit := mem_inter.mpr ⟨u.unit,mem_powers.mpr ⟨hi,fun _ h => h⟩⟩
  proper := fun h => u.proper (mem_inter.mp h).1
  upward := by
    intro A ha B hb h
    obtain ⟨b,s⟩ := mem_powers.mp hb
    exact mem_inter.mpr ⟨u.upward _ (mem_inter.mp ha).1 _
      (mem_powers.mpr ⟨sub b,s⟩) h,hb⟩
  inter := by
    intro A ha B hb
    obtain ⟨a,a'⟩ := mem_inter.mp ha
    obtain ⟨b,b'⟩ := mem_inter.mp hb
    obtain ⟨ad,ai⟩ := mem_powers.mp a'
    exact mem_inter.mpr ⟨u.inter _ a _ b,mem_powers.mpr
      ⟨m.intersection ad (mem_powers.mp b').1,fun _ h => ai (mem_inter.mp h).1⟩⟩
  decides := by
    intro A ha
    obtain ⟨ad,ai⟩ := mem_powers.mp ha
    rcases u.decides _ (mem_powers.mpr ⟨sub ad,ai⟩) with h|h
    · exact .inl (mem_inter.mpr ⟨h,ha⟩)
    · exact .inr (mem_inter.mpr ⟨h,mem_powers.mpr
        ⟨m.difference hi ad,fun _ t => (mem_sdiff.mp t).1⟩⟩)
  complete := by
    intro x hx h
    have hc : powers D I ∈ D := m.power _ hi
    have t : ∀ n, x n ∈ powers D I := fun n => (mem_inter.mp (h n)).2
    have l : seqZ x ∈ D := old _ hc (fun n => ⟨_,t n⟩) hx
    exact mem_inter.mpr ⟨u.complete x hx (fun n => (mem_inter.mp (h n)).1),
      mem_powers.mpr ⟨Measure.meet_mem m hi hc l t,sep_subset⟩⟩

theorem traceMeasure (j : Integration.Joint Ω D K W) (hκ : κ.toZFSet ∈ W)
    (u : IsMeasure W κ.toZFSet U) : IsMeasure D κ.toZFSet (U ∩ powers D κ.toZFSet) := by
  have w := j.construction.witness
  have hi := w.ordinals κ hκ
  have e := j.tests κ hκ
  rw [← j.identity] at e
  have f := e.family
  rw [e.alphabet] at f
  exact (f _).mp ⟨j.zfc.1.intersection u.internal (w.sub (j.zf.power _ hi)),
    restrictUltra j.zf w.sub j.plays hi u⟩

theorem restrictNormal (m : ModelsZF D) (sub : D ⊆ W) (hi : I ∈ D)
    (u : OrdNormal W I U) (v : IsMeasure D I V) (eq : V = U ∩ powers D I) :
    OrdNormal D I V := by
  have inc : V ⊆ U := fun _ h => (mem_inter.mp (eq ▸ h : _ ∈ U ∩ powers D I)).1
  refine ⟨v,?_,?_⟩
  · intro x hx
    have e : Expressible (fun _ (r : Option (Fin 1) → Z) => r (some 0) ∈ r none) := by
      firstOrder
    rw [eq]
    exact mem_inter.mpr ⟨u.tails x hx,mem_powers.mpr
      ⟨e.sep m hi ![x] (by intro i; fin_cases i; exact m.trans _ hi hx),sep_subset⟩⟩
  · intro F hf fn
    have g : IsFunc I U F := by
      refine ⟨?_,fn.2⟩
      intro z hz
      obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (fn.1 hz)
      obtain ⟨hx,hy⟩ := pair_mem_prod.mp (fn.1 hz)
      exact pair_mem_prod.mpr ⟨hx,inc hy⟩
    have same : ordDiagonal I V F = ordDiagonal I U F := by
      ext i
      rw [ordDiagonal,ordDiagonal,mem_sep,mem_sep]
      apply and_congr_right
      intro _
      constructor
      · intro a x hx
        obtain ⟨A,hA,p,t⟩ := a x hx
        exact ⟨A,inc hA,p,t⟩
      · intro a x hx
        obtain ⟨A,_,p,t⟩ := a x hx
        exact ⟨A,(pair_mem_prod.mp (fn.1 p)).2,p,t⟩
    have e : Expressible (fun _ (r : Option (Fin 2) → Z) =>
        ∀ x ∈ r none, ∃ A ∈ r (some 0), pair x A ∈ r (some 1) ∧ r none ∈ A) := by
      firstOrder
    have d : ordDiagonal I V F ∈ D :=
      e.sep m hi ![V,F] (by intro i; fin_cases i; exact v.internal; exact hf)
    have a : ordDiagonal I V F ∈ U := same.symm ▸ u.diagonal F (sub hf) g
    exact (show ordDiagonal I V F ∈ U ∩ powers D I from
      mem_inter.mpr ⟨a,mem_powers.mpr ⟨d,sep_subset⟩⟩) |> fun h => (congrArg
        (fun Y => ordDiagonal I V F ∈ Y) eq).mpr h

theorem traceNormal (j : Integration.Joint Ω D K W) (hκ : κ.toZFSet ∈ W)
    (u : OrdNormal W κ.toZFSet U) : OrdNormal D κ.toZFSet (U ∩ powers D κ.toZFSet) :=
  restrictNormal j.zf j.construction.witness.sub (j.construction.witness.ordinals κ hκ)
    u (traceMeasure j hκ u.toIsMeasure) rfl

theorem traceLaws (j : Integration.Joint Ω D K W) (hκ : κ.toZFSet ∈ W)
    (u : OrdNormal W κ.toZFSet U) :
    let T := U ∩ powers D κ.toZFSet
    T ∈ D ∧ OrdNormal D κ.toZFSet T ∧ CompleteBelow D κ.toZFSet T ∧
      ∀ x ∈ κ.toZFSet, ({x} : Z) ∉ T := by
  have t := traceNormal j hκ u
  exact ⟨t.internal,t,t.complete_below j.zf (isOrdinal_toZFSet κ),fun _ hx => t.nonprincipal hx⟩

#print axioms traceLaws
end
end UniversalDet.MitchellChoice

import Foundations.Earliest

/-! Substituting an internal ancillary input into the two tables. -/
namespace UniversalDet.Foundations.Machine
noncomputable section
open ZFSet Search.Code
variable {M X B C Y H : Z}

theorem composition (m : ModelsZF M) (hb : B ∈ M) (hc : C ∈ M) (hy : Y ∈ M)
    {f : Letter B → Letter C} {k : Letter C → Letter Y}
    (hf : letterZ f ∈ M) (hk : letterZ k ∈ M) : letterZ (k ∘ f) ∈ M := by
  have eq : letterZ (k ∘ f) = Iteration.compose B C Y (letterZ f) (letterZ k) := by
    ext z
    constructor
    · intro h
      obtain ⟨b,rfl⟩ := mem_range.mp h
      exact Iteration.pair_mem_compose.mpr ⟨b.property,(k (f b)).property,_,(f b).property,
        (letterZ_at f b _).mpr rfl,(letterZ_at k (f b) _).mpr rfl⟩
    · intro h
      obtain ⟨b,bh,y,_,rfl,c,_,e,r⟩ := mem_pairSep.mp h
      let a : Letter B := ⟨b,bh⟩
      obtain rfl := (letterZ_at f a c).mp e
      exact (letterZ_at (k ∘ f) a y).mpr ((letterZ_at k (f a) y).mp r)
  rw [eq]
  exact m.compose_mem hb hc hy hf hk

theorem substitute (m : ModelsZF M) (hb : B ∈ M) (hc : C ∈ M) (hx : X ∈ M) (hy : Y ∈ M)
    {f : Letter B → Letter C} {step : Letter C → Letter X → Letter Y}
    (hf : letterZ f ∈ M) (hh : H ∈ M) (t : Table H step) :
    ∃ K ∈ M, Table K (step ∘ f) := by
  let Q := fun (D : Z) (v : Option (Fin 6) → Z) =>
    ∃ b ∈ v (some 0), ∃ x ∈ v (some 1), ∃ y ∈ v (some 2),
    ∃ p ∈ D, p = pair b x ∧ v none = pair p y ∧
    ∃ c ∈ v (some 3), pair b c ∈ v (some 4) ∧
      ∃ q ∈ D, q = pair c x ∧ pair q y ∈ v (some 5)
  have code : Expressible Q := by unfold Q; firstOrder
  let v := ![B,X,Y,C,letterZ f,H]
  let K := (prod (prod B X) Y).sep fun z => Q M (bindVar z v)
  have hk : K ∈ M :=
    code.sep m (m.product (m.product hb hx) hy) v (by
      intro i; fin_cases i; exact hb; exact hx; exact hy; exact hc; exact hf; exact hh)
  refine ⟨K,hk,?_⟩
  intro b x y
  constructor
  · intro h
    obtain ⟨r,_,a,_,z,_,p,_,rfl,e,c,_,k,q,_,rfl,w⟩ := (mem_sep.mp h).2
    obtain ⟨eq,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    have eq := (letterZ_at f b c).mp k
    change pair (pair c x.val) y ∈ H at w
    rw [← eq] at w
    exact (t (f b) x _).mp w
  · rintro rfl
    have a := m.trans _ hx x.property
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨(pack b x).property,(step (f b) x).property⟩,
      _,b.property,_,x.property,_,(step (f b) x).property,_,
      m.ordered (m.trans _ hb b.property) a,rfl,rfl,_,(f b).property,
      (letterZ_at f b _).mpr rfl,_,m.ordered (m.trans _ hc (f b).property) a,
      rfl,(t _ _ _).mpr rfl⟩

end
end UniversalDet.Foundations.Machine

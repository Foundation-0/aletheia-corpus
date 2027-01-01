import Continuum.Descending
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Comparison.Hull
open CanonicalContinuum.Matrix CanonicalContinuum.Cone
noncomputable section
variable {M V B C A X Y K G P R I t x y z : Z}
variable {α β γ : Type} {T U : Z → Prop} {Q : Env α → Prop}

/-- Relativization of each formula to a definable inner class.
Assignments may even contain parameters outside the class. -/
theorem relativize (s : B ⊆ C) (h : Class C T B) (φ : Form α) :
    Pred C T (Holds B φ) := by
  induction φ with
  | eq i j => exact Pred.pure (.eq i j)
  | mem i j => exact Pred.pure (.mem i j)
  | pred i => exact Pred.pure (.pred i)
  | neg _ ih => exact ih.neg
  | conj _ _ a b => exact a.conj b
  | @ex α φ ih =>
    have e : Pred C T (fun v : Env (Option α) => v none ∈ B) :=
      h.relabel (fun _ => none)
    apply (e.conj ih).bind.change
    intro v _
    refine ⟨fun ⟨x,_,k,p⟩ => ⟨x,k,p⟩,?_⟩
    rintro ⟨x,a,b⟩
    exact ⟨x,s a,a,b⟩

theorem ascend (s : B ⊆ C) (h : Class C T B) (a : Def B T x) : Def C T x := by
  obtain ⟨k,_,φ,v,u,b,l⟩ := def_iff.mp a
  have e := (relativize s h φ).constants (fun i => parameter (s (u i)) (b i))
  refine ⟨s k,(Pred.conj h e).change ?_⟩
  intro w _
  exact ⟨fun i => (l _ i.1).mp i.2,fun r => ⟨r.symm ▸ k,(l _ (r.symm ▸ k)).mpr r⟩⟩

theorem Class.enlarge (h : Class C T B) (u : ∀ y, T y → U y) : Class C U B := by
  obtain ⟨α,c,v,φ,a,b,k⟩ := h
  exact ⟨α,c,v,φ,a,fun i => u _ (b i),k⟩

theorem bounded_capture (m : ModelsZF B) (s : Shared B C) (d : Descent B C T U)
    (a : Def C T x) (sub : x ⊆ B) : Def B U x := by
  have k := (s.ordinals _).mp (s.model.1.rankOrdinal a.1)
  exact d.subsets m a (m.rank_mem k) fun y h => rankIn_iff.mpr ⟨sub h,rank_lt_of_mem h⟩

theorem pay_down (m : ModelsZF B) (s : Shared B C) (d : Descent B C T U)
    (hx : X ∈ B) (p : IsPayoff C X A) (a : Def C T A) :
    IsPayoff B X A ∧ Def B U A := by
  have sub : A ⊆ B := by
    intro y h
    obtain ⟨v,rfl⟩ := p.2 _ h
    exact s.plays X hx v (s.model.1.trans _ p.1 h)
  have t := bounded_capture m s d a sub
  exact ⟨⟨t.1,p.2⟩,t⟩

theorem pay_equal (m : ModelsZF B) (s : Shared B C) (d : Descent B C T T)
    (ground : Class C T B) (hx : X ∈ B) :
    (IsPayoff C X A ∧ Def C T A) ↔ (IsPayoff B X A ∧ Def B T A) :=
  ⟨fun h => pay_down m s d hx h.1 h.2,fun h =>
    ⟨⟨s.ground h.1.1,h.1.2⟩,ascend s.ground ground h.2⟩⟩

end
end CanonicalContinuum.Definition

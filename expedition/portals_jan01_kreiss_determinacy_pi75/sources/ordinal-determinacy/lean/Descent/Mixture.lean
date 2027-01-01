import Literature.Seeds
import Exclusion.Def

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000

/-- The heterogeneous version of Literature.ComparisonStep.avg. -/
def mix (D J U F : Z) := (powers D J).sep fun A => AE U fun i => A ∈ ev F i

theorem mix_iff (a : A ∈ powers D J) :
    A ∈ mix D J U F ↔ AE U fun i => A ∈ ev F i := mem_sep.trans (and_iff_right a)

theorem mixed (m : ModelsZF D) (u : IsMeasure D I U) (k : J ∈ D) (f : Family D I J F) :
    IsMeasure D J (mix D J U F) := by
  have r := f.1
  have b := u.internal
  have old : mix D J U F ∈ D := Rel.sep m (m.power _ k) (by model)
  apply from_tests m k old sep_subset
  · intro A a
    by_cases l : AE U fun i => A ∈ ev F i
    · exact .inl (mem_sep.mpr ⟨a,l⟩)
    have d := (mem_powers.mp a).1
    exact .inr (mem_sep.mpr ⟨mem_powers.mpr ⟨m.difference k d,fun _ e => (mem_sdiff.mp e).1⟩,
      (AE.other l m u (by model)).mono u fun _ t n => ((f.atIndex t).decides _ a).resolve_left n⟩)
  intro s hs
  have t := AE.count m u hs (P := fun A i => A ∈ mix D J U F → A ∈ ev F i) (by model)
    fun A _ => by
      by_cases d : A ∈ mix D J U F
      · exact AE.mono (mem_sep.mp d).2 u fun _ _ t _ => t
      exact .of_all u fun _ _ e => (d e).elim
  obtain ⟨i,a,z⟩ := t.get u
  obtain ⟨X,l,k⟩ := (f.atIndex a).common m hs
  obtain ⟨_,b⟩ := (f.atIndex a).nonempty l
  exact ⟨_,((f.atIndex a).parts l).2 b,fun _ e q => k _ e (z _ e q) b⟩

theorem mix_ae (m : ModelsZF D) (u : IsMeasure D I U) (k : J ∈ D) (f : Family D I J F)
    {p : Z → Prop} (d : Pred D p) :
    AE (mix D J U F) p ↔ AE U fun i => AE (ev F i) p := by
  have a : J.sep p ∈ powers D J := mem_powers.mpr ⟨Rel.sep m k d,sep_subset⟩
  constructor
  · intro h
    exact ((mix_iff a).mp (h.to_sep (mixed m u k f) (mem_powers.mp a).1)).mono u
      fun _ _ e => AE.of_sep e
  intro h
  exact AE.of_sep ((mix_iff a).mpr
    (h.mono u fun _ i e => e.to_sep (f.atIndex i) (mem_powers.mp a).1))

theorem mix_fn (m : ModelsZF D) (k : J ∈ D) (f : F ∈ D) :
    Fn D fun u => mix D J u F := by
  have p := m.power _ k
  unfold mix
  model

end
end VerificationMaster.Descent

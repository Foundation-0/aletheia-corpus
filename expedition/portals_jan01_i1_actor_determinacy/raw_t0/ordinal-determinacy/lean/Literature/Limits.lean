import Literature.Decrease
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace ComparisonStep
open Propagation
variable {S T E R' U' V' : Z}


theorem test_event (m : ModelsZF D) (u : IsMeasure D K U) (f : Family D K K F)
    (a : A ∈ powers D K) :
    test K (measures D K) F A ∈ U ↔ AE U fun i => A ∩ i ∈ ev F i := by
  have l := test_internal m (dom u) (measures_internal m (dom u)) f.1 (mem_powers.mp a).1
  exact Iff.trans (show test K (measures D K) F A ∈ U ↔
    AE U fun i => i ∈ test K (measures D K) F A from
      ⟨AE.of_mem,fun b => b.to_mem u (mem_powers.mpr ⟨l,sep_subset⟩)⟩)
    (AE.congr u fun _ k => test_iff f.2 (entry f.2 k))

theorem characterize (m : ModelsZF D) (o : K.IsOrdinal)
    (u : IsMeasure D K U) (v : IsMeasure D K V) :
    Ketonen D K V U ↔ ∃ F, Represents D K U V F ∧ AE U fun i => i ∈ ev F i := by
  have l (F : Z) (f : Family D K K F) (e : AE U fun i => i ∈ ev F i)
      (A : Z) (a : A ∈ powers D K) :
      test K (measures D K) F A ∈ U ↔ AE U fun i => A ∈ ev F i := by
    rw [test_event m u f a]
    apply AE.by_agreement u
    exact e.mono u fun i b y =>
      ⟨fun t => (f.atIndex b).upward _ t _ a (fun _ z => (mem_inter.mp z).1),
       fun t => (f.atIndex b).inter _ t _ y⟩
  constructor
  · rintro ⟨F,r,s,t⟩
    have b := (test_event m u ⟨r,s⟩ (v.onAlgebra v.unit)).mp
      ((t _ (v.onAlgebra v.unit)).mp v.unit)
    have e := b.mono u (q := fun i => i ∈ ev F i) fun i a c =>
      Eq.mp (congrArg (fun z => z ∈ ev F i) (show K ∩ i = i from ZFSet.ext fun z =>
        mem_inter.trans ⟨And.right,fun h => ⟨o.mem_trans h a,h⟩⟩)) c
    exact ⟨_,⟨⟨r,s⟩,fun _ a => (t _ a).trans (l F ⟨r,s⟩ e _ a)⟩,e⟩
  rintro ⟨F,h,e⟩
  exact ⟨_,h.1.1,h.1.2,fun _ a => (h.2 _ a).trans (l _ h.1 e _ a).symm⟩

theorem Represents.event_iff (m : ModelsZF D) (u : IsMeasure D K U) (v : IsMeasure D K V)
    (f : Represents D K U V F) {p : Z → Prop} (r : Pred D p) :
    AE V p ↔ AE U fun i => AE (ev F i) p := by
  have a : K.sep p ∈ powers D K := mem_powers.mpr ⟨Rel.sep m (dom u) r,sep_subset⟩
  have e {B} (b : IsMeasure D K B) : AE B p ↔ K.sep p ∈ B :=
    ⟨fun t => t.closed m b r,AE.of_sep⟩
  exact (e v).trans ((f.2 _ a).trans (AE.congr u fun _ k => (e (f.1.atIndex k)).symm))

def avg (D K U F : Z) := (powers D K).sep fun A => AE U fun i => A ∈ ev F i

theorem average (m : ModelsZF D) (u : IsMeasure D K U) (f : Family D K K F) :
    IsMeasure D K (avg D K U F) ∧ Represents D K U (avg D K U F) F := by
  have r := f.1
  have k := dom u
  have b := u.internal
  have old : avg D K U F ∈ D := Rel.sep m (m.power _ k) (by model)
  refine ⟨from_tests m k old sep_subset ?_ ?_,f,fun _ t => mem_sep.trans (and_iff_right t)⟩
  · intro A a
    by_cases l : AE U fun i => A ∈ ev F i
    · exact .inl (mem_sep.mpr ⟨a,l⟩)
    have d := (mem_powers.mp a).1
    exact .inr (mem_sep.mpr ⟨mem_powers.mpr ⟨m.difference k d,fun _ e => (mem_sdiff.mp e).1⟩,
      (AE.other l m u (by model)).mono u fun _ t n => ((f.atIndex t).decides _ a).resolve_left n⟩)
  intro s hs
  have t := AE.count m u hs (P := fun A i => A ∈ avg D K U F → A ∈ ev F i) (by model)
    fun A _ => by
      by_cases d : A ∈ avg D K U F
      · exact AE.mono (mem_sep.mp d).2 u fun _ _ t _ => t
      exact .of_all u fun _ _ e => (d e).elim
  obtain ⟨i,a,z⟩ := t.get u
  obtain ⟨X,l,k⟩ := (f.atIndex a).common m hs
  obtain ⟨_,b⟩ := (f.atIndex a).nonempty l
  exact ⟨_,((f.atIndex a).parts l).2 b,fun _ e q => k _ e (z _ e q) b⟩

end ComparisonStep

end
end UniversalDet.Literature

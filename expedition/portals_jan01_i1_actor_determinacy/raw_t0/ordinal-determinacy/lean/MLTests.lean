import MLTrace
import MLVerdicts

/-! Strict prefix tests are exactly Mitchell comparison on normal
    measures. The bounded test table is independent of representatives. -/
namespace UniversalDet.MitchellChoice.Descent
noncomputable section
open ZFSet Forcing Iteration Search.Code Search.Code.Small Measure TA
variable {W I U V A B C L F i p : Z}

def trial (I F A : Z) := I.sep fun i => pair i (A ∩ i) ∈ F

def AtBit (C F A i : Z) := ∃ B ∈ C, Slice A i B ∧ pair i B ∈ F

theorem at_bit (m : ModelsZF W) (a : A ∈ powers W I) (hi : i ∈ W) :
    AtBit (powers W I) F A i ↔ pair i (A ∩ i) ∈ F := by
  have v : A ∩ i ∈ powers W I := mem_powers.mpr
    ⟨m.intersection (mem_powers.mp a).1 hi,fun _ h => (mem_powers.mp a).2 (mem_inter.mp h).1⟩
  simp [AtBit,TA.slice_iff,v]

theorem trial_in (m : ModelsZF W) (hi : I ∈ W) (f : F ∈ W) (a : A ∈ powers W I) :
    trial I F A ∈ powers W I := by
  have c : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      AtBit (v (some 0)) (v (some 1)) (v (some 2)) (v none)) := by
    unfold AtBit Slice
    firstOrder
  have eq : trial I F A = I.sep (AtBit (powers W I) F A) := by
    ext i
    rw [trial,mem_sep,mem_sep]
    exact and_congr_right fun e => (at_bit m a (m.trans _ hi e)).symm
  rw [eq]
  exact mem_powers.mpr ⟨c.sep m hi ![powers W I,F,A] (by
    intro j; fin_cases j
    exact m.power _ hi
    exact f
    exact (mem_powers.mp a).1),sep_subset⟩

def Works (I C U V F : Z) := ∀ A ∈ C, A ∈ U ↔
  ∃ B ∈ V, ∀ i ∈ I, i ∈ B ↔ AtBit C F A i

theorem works_iff (m : ModelsZF W) (hi : I ∈ W) (v : IsMeasure W I V) :
    Works I (powers W I) U V F ↔ ∀ A ∈ powers W I, A ∈ U ↔ trial I F A ∈ V := by
  unfold Works
  apply forall_congr'
  intro A
  apply forall_congr'
  intro a
  have eq (i) (k : i ∈ I) : i ∈ trial I F A ↔ AtBit (powers W I) F A i :=
    mem_sep.trans ((and_iff_right k).trans (at_bit m a (m.trans _ hi k)).symm)
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨B,b,e⟩
    have t : B = trial I F A := by
      ext i
      by_cases l : i ∈ I
      · exact (e _ l).trans (eq _ l).symm
      exact iff_of_false (fun k => l ((v.parts b).2 k)) (fun k => l (mem_sep.mp k).1)
    exact t ▸ b
  exact fun b => ⟨_,b,eq⟩

abbrev space (W I : Z) := powers W (prod I (powers W I))

theorem reduces_iff (m : ModelsZF W) (hi : I ∈ W) (v : IsMeasure W I V) :
    TA.Reduces W I U V ↔ ∃ F ∈ space W I, Works I (powers W I) U V F := by
  constructor
  · rintro ⟨L,l,G,g,h⟩
    let F := filterPairs (prod I (powers W I)) fun i B => ∃ T ∈ L, pair i T ∈ G ∧ B ∈ T
    have c : Definable (α := Fin 2) (fun _ t i B => ∃ T ∈ t 0, pair i T ∈ t 1 ∧ B ∈ T) := by
      intro α v i b
      firstOrder
    have f : F ∈ W := internal_pairs m (m.product hi (m.power _ hi)) (@c) (v := ![L,G])
      (by intro j; fin_cases j; exact l; exact g)
    refine ⟨F,mem_powers.mpr ⟨f,sep_subset⟩,(works_iff m hi v).mpr ?_⟩
    intro A a
    rw [h _ a]
    have eq : TA.test I L G A = trial I F A := by
      ext i
      rw [TA.test,trial,mem_sep,mem_sep]
      apply and_congr_right
      intro k
      have b : A ∩ i ∈ powers W I := mem_powers.mpr
        ⟨m.intersection (mem_powers.mp a).1 (m.trans _ hi k),
          fun _ t => (mem_powers.mp a).2 (mem_inter.mp t).1⟩
      unfold F
      rw [pair_filterPairs,pair_mem_prod,and_iff_right ⟨k,b⟩]
      simp [TA.At,TA.slice_iff]
    rw [eq]
  rintro ⟨F,f,k⟩
  let C := powers W I
  have z : C ∈ W := m.power _ hi
  have code : Definable (α := Fin 1) (fun _ t i B => pair i B ∈ t 0) := by
    intro α w i B
    firstOrder
  obtain ⟨G,g,fn,u⟩ := section_graph m hi z (@code) (v := ![F])
    (by intro j; fin_cases j; exact (mem_powers.mp f).1)
  refine ⟨powers W C,m.power _ z,G,g,?_⟩
  intro A a
  rw [(works_iff m hi v).mp k _ a]
  have e : TA.test I (powers W C) G A = trial I F A := by
    ext i
    by_cases d : i ∈ I
    · have b : A ∩ i ∈ C := mem_powers.mpr
        ⟨m.intersection (mem_powers.mp a).1 (m.trans _ hi d),
          fun _ t => (mem_powers.mp a).2 (mem_inter.mp t).1⟩
      rw [TA.test_iff fn (u _ d),mem_sep,and_iff_right b,trial,mem_sep,and_iff_right d]
      rfl
    exact iff_of_false (fun l => d (mem_sep.mp l).1) (fun l => d (mem_sep.mp l).1)
  rw [e]

theorem normal_test (m : ModelsZF W) (hi : I ∈ W) (o : I.IsOrdinal)
    (u : IsMeasure W I U) (v : OrdNormal W I V) :
    Mitchell W I U V ↔ TA.Reduces W I U V := by
  refine ⟨fun h => h.reduces m hi u v,?_⟩
  intro h
  obtain ⟨F,f,k⟩ := (reduces_iff m hi v.toIsMeasure).mp h
  let C := powers W I
  have z : C ∈ W := m.power _ hi
  have code : Definable (α := Fin 1) (fun _ t i B =>
      (∀ j ∈ B, j ∈ i) ∧ pair i B ∈ t 0) := by
    intro α w i B
    firstOrder
  obtain ⟨G,g,fn,l⟩ := section_graph m hi z (@code) (v := ![F])
    (by intro j; fin_cases j; exact (mem_powers.mp f).1)
  have t : Rep W I (powers W C) G := ⟨m.power _ z,g,fn⟩
  refine ⟨_,_,t,?_⟩
  intro K p r
  have e (A : Z) (a : A ∈ C) (cut : CutClass V p A) : Belongs V p G ↔ A ∈ U := by
    rw [cut.test_iff m hi v.toIsMeasure (mem_powers.mp a).1 r t,
      (works_iff m hi v.toIsMeasure).mp k _ a]
    have eq : TA.test I (powers W C) G A = trial I F A := by
      ext i
      by_cases d : i ∈ I
      · have b : A ∩ i ∈ C := mem_powers.mpr
          ⟨m.intersection (mem_powers.mp a).1 (m.trans _ hi d),
            fun _ w => (mem_powers.mp a).2 (mem_inter.mp w).1⟩
        rw [TA.test_iff fn (l _ d),mem_sep,and_iff_right b,trial,mem_sep,and_iff_right d]
        exact and_iff_right (fun _ s => (mem_inter.mp s).2)
      exact iff_of_false (fun l => d (mem_sep.mp l).1) (fun l => d (mem_sep.mp l).1)
    rw [eq]
  constructor
  · rintro ⟨S,s,w⟩
    have sub : ∃ T ∈ V, ∀ i ∈ T, ∀ x, pair i x ∈ p → x ⊆ i :=
      ⟨_,s,fun i d x j => (mem_sep.mp (w _ d _ j _ (l _ ((v.toIsMeasure.parts s).2 d)))).2.1⟩
    obtain ⟨A,a,c⟩ := v.collapse m hi o r sub
    exact ⟨_,(e _ a c).mp ⟨_,s,w⟩,c⟩
  rintro ⟨A,a,c⟩
  exact (e _ (u.onAlgebra a) c).mpr a

#print axioms normal_test
end
end UniversalDet.MitchellChoice.Descent

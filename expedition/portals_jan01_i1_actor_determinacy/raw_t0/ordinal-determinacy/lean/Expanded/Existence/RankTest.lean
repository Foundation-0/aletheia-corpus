import MLTests

/-!
The strict prefix criterion as an actual graph on the internal power
set. A test table provides the graph by taking its sections on cuts.
Conversely, values at initial segments recover a test table.
-/
namespace UniversalDet.Expanded.RankTest
noncomputable section
open ZFSet Forcing Search.Code Search.Code.Small Measure TA Iteration MitchellChoice.Descent
variable {W I U V T R S F : Z}

def Reduction (W I U V R : Z) :=
  R ∈ W ∧ IsFunc (powers W I) (powers W I) R ∧
    (∀ A B, pair A B ∈ R → (A ∈ U ↔ B ∈ V)) ∧
    ∀ A B X Y, pair A B ∈ R → pair X Y ∈ R →
      ∀ i ∈ I, A ∩ i = X ∩ i → (i ∈ B ↔ i ∈ Y)

theorem of_table (m : ModelsZF W) (hi : I ∈ W) (v : IsMeasure W I V)
    (hf : F ∈ space W I) (p : Works I (powers W I) U V F) :
    ∃ R, Reduction W I U V R := by
  let C := powers W I
  have hc : C ∈ W := m.power _ hi
  have code : Definable (α := Fin 2) (fun _ t A i => AtBit (t 0) (t 1) A i) := by
    intro α f A i
    unfold AtBit Slice
    firstOrder
  obtain ⟨R,hr,fn,h⟩ := section_graph m hc hi (@code) (v := ![C,F])
    (by intro j; fin_cases j; exact hc; exact (mem_powers.mp hf).1)
  have val (A B : Z) (r : pair A B ∈ R) : B = trial I F A := by
    have a := (pair_mem_prod.mp (fn.1 r)).1
    rw [(fn.2 A a).unique r (h A a)]
    ext i
    rw [mem_sep,trial,mem_sep]
    exact and_congr_right fun k => at_bit m a (m.trans _ hi k)
  refine ⟨R,hr,fn,?_,?_⟩
  · intro A B r
    rw [val _ _ r]
    exact (works_iff m hi v).mp p A (pair_mem_prod.mp (fn.1 r)).1
  intro A B X Y r s i _ eq
  rw [val _ _ r,val _ _ s,trial,trial,mem_sep,mem_sep,eq]

theorem to_table (m : ModelsZF W) (hi : I ∈ W) (v : IsMeasure W I V)
    (r : Reduction W I U V R) :
    ∃ F ∈ space W I, Works I (powers W I) U V F := by
  obtain ⟨hr,fn,red,pre⟩ := r
  let C := powers W I
  have hc : C ∈ W := m.power _ hi
  let F := filterPairs (prod I C) fun i A => ∃ X ∈ C, pair A X ∈ R ∧ i ∈ X
  have code : Definable (α := Fin 2) (fun _ t i A =>
      ∃ X ∈ t 0, pair A X ∈ t 1 ∧ i ∈ X) := by
    intro α f i A
    firstOrder
  have hf : F ∈ W := internal_pairs m (m.product hi hc) (@code) (v := ![C,R])
    (by intro q; fin_cases q; exact hc; exact hr)
  refine ⟨_,mem_powers.mpr ⟨hf,sep_subset⟩,(works_iff m hi v).mpr ?_⟩
  intro A a
  obtain ⟨B,b,_⟩ := fn.2 A a
  have hb := (mem_powers.mp (pair_mem_prod.mp (fn.1 b)).2).2
  have eq : B = trial I F A := by
    ext i
    rw [trial,mem_sep]
    by_cases k : i ∈ I
    · have c : A ∩ i ∈ C := mem_powers.mpr
        ⟨m.intersection (mem_powers.mp a).1 (m.trans _ hi k),
          fun _ t => (mem_powers.mp a).2 (mem_inter.mp t).1⟩
      have d : A ∩ i = (A ∩ i) ∩ i := by ext; simp only [mem_inter]; tauto
      unfold F
      rw [and_iff_right k,pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨k,c⟩)]
      constructor
      · intro h
        obtain ⟨Y,y,_⟩ := fn.2 _ c
        exact ⟨Y,(pair_mem_prod.mp (fn.1 y)).2,y,(pre _ _ _ _ b y i k d).mp h⟩
      exact fun ⟨_,_,y,h⟩ => (pre _ _ _ _ b y i k d).mpr h
    exact iff_of_false (fun t => k (hb t)) (fun t => k t.1)
  exact eq ▸ red A B b

theorem criterion (m : ModelsZF W) (hi : I ∈ W) (o : I.IsOrdinal)
    (u : IsMeasure W I U) (v : OrdNormal W I V) :
    Mitchell W I U V ↔ ∃ R, Reduction W I U V R := by
  rw [normal_test m hi o u v,reduces_iff m hi v.toIsMeasure]
  exact ⟨fun ⟨_,hf,p⟩ => of_table m hi v.toIsMeasure hf p,
    fun ⟨_,r⟩ => to_table m hi v.toIsMeasure r⟩

theorem Reduction.comp (m : ModelsZF W) (hi : I ∈ W) (o : I.IsOrdinal)
    (r : Reduction W I U V R) (s : Reduction W I V T S) :
    Reduction W I U T (compose (powers W I) (powers W I) (powers W I) R S) := by
  obtain ⟨hr,fr,redr,pr⟩ := r
  obtain ⟨hs,fs,reds,ps⟩ := s
  have c := m.power _ hi
  refine ⟨m.compose_mem c c c hr hs,compose_function fr fs,?_,?_⟩
  · intro A X h
    obtain ⟨_,_,B,_,b,x⟩ := pair_mem_compose.mp h
    exact (redr A B b).trans (reds B X x)
  intro A B X Y b y i hi eq
  obtain ⟨_,_,P,_,p,p'⟩ := pair_mem_compose.mp b
  obtain ⟨_,_,Q,_,q,q'⟩ := pair_mem_compose.mp y
  apply ps _ _ _ _ p' q' i hi
  ext j
  rw [mem_inter,mem_inter]
  apply and_congr_left
  intro hj
  apply pr _ _ _ _ p q j (o.mem_trans hj hi)
  ext z
  rw [mem_inter,mem_inter]
  apply and_congr_left
  intro hz
  have t := (o.mem hi).mem_trans hz hj
  have h : z ∈ A ∩ i ↔ z ∈ X ∩ i := by rw [eq]
  simpa only [mem_inter,t,and_true] using h

theorem transitive (m : ModelsZF W) (hi : I ∈ W) (o : I.IsOrdinal)
    (u : IsMeasure W I U) (v : OrdNormal W I V) (t : OrdNormal W I T)
    (a : Mitchell W I U V) (b : Mitchell W I V T) : Mitchell W I U T := by
  obtain ⟨_,r⟩ := (criterion m hi o u v).mp a
  obtain ⟨_,s⟩ := (criterion m hi o v.toIsMeasure t).mp b
  exact (criterion m hi o u t).mpr ⟨_,r.comp m hi o s⟩

end
end UniversalDet.Expanded.RankTest

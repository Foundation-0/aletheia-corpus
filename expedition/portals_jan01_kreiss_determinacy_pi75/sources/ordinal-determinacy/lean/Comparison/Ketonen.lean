import Comparison.Decode

/-! The same internal function is tested on the full internal power
set. Only bounded formulas are needed for reflection. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

def measures (D I : Z) := (powers D (powers D I)).sep (IsMeasure D I)

theorem measures_iff : T ∈ measures D I ↔ IsMeasure D I T :=
  ⟨fun h => (mem_sep.mp h).2,fun h => mem_sep.mpr ⟨mem_powers.mpr ⟨h.internal,h.onAlgebra⟩,h⟩⟩

def Slice (A i B : Z) :=
  (∀ x ∈ B, x ∈ A ∧ x ∈ i) ∧ ∀ x ∈ i, x ∈ A → x ∈ B

theorem slice_iff : Slice A i B ↔ B = A ∩ i := by
  constructor
  · rintro ⟨h,k⟩
    ext x
    rw [mem_inter]
    exact ⟨h x,fun w => k x w.2 w.1⟩
  · rintro rfl
    exact ⟨fun _ h => mem_inter.mp h,fun _ h k => mem_inter.mpr ⟨k,h⟩⟩

def At (L F A i : Z) := ∃ T ∈ L, pair i T ∈ F ∧ ∃ B ∈ T, Slice A i B
def test (I L F A : Z) := I.sep (At L F A)

theorem test_iff (fn : IsFunc I L F) (e : pair i T ∈ F) :
    i ∈ test I L F A ↔ A ∩ i ∈ T := by
  obtain ⟨hi,ht⟩ := pair_mem_prod.mp (fn.1 e)
  constructor
  · intro k
    obtain ⟨_,S,_,u,B,h,r⟩ := mem_sep.mp k
    obtain rfl := (fn.2 i hi).unique e u
    exact slice_iff.mp r ▸ h
  · exact fun h => mem_sep.mpr ⟨hi,_,ht,e,_,h,slice_iff.mpr rfl⟩

/-- Goldberg 3.4, including an internal sequence of measures on I
even at exceptional indices. -/
def Ketonen (D I U V : Z) :=
  ∃ F ∈ D, IsFunc I (measures D I) F ∧
    ∀ A ∈ powers D I, A ∈ U ↔ test I (measures D I) F A ∈ V

theorem test_internal (m : ModelsZF D) (hi : I ∈ D) (hl : L ∈ D)
    (hf : F ∈ D) (ha : A ∈ D) : test I L F A ∈ D := by
  have p : Expressible (fun _ (v : Option (Fin 3) → Z) =>
    At (v (some 0)) (v (some 1)) (v (some 2)) (v none)) := by unfold At Slice; firstOrder
  exact p.sep m hi ![L,F,A] (by intro j; fin_cases j; exact hl; exact hf; exact ha)

def TestSpec (I L F A B : Z) := ∀ x ∈ I, x ∈ B ↔ At L F A x

theorem test_spec (sub : B ⊆ I) : TestSpec I L F A B ↔ B = test I L F A := by
  constructor
  · intro k
    ext x
    rw [test,mem_sep]
    exact ⟨fun h => ⟨sub h,(k _ (sub h)).mp h⟩,fun h => (k _ h.1).mpr h.2⟩
  · rintro rfl x hx
    exact mem_sep.trans (and_iff_right hx)

theorem Hull.test_mem (h : Hull M Y) (m : ModelsZF D) (sub : Y ⊆ D)
    (hi : I ∈ M) (hl : L ∈ M) (hf : F ∈ M) (ha : A ∈ M)
    (box : powers D I ∈ M) : test I L F A ∈ M := by
  have code : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      v none ∈ v (some 4) ∧ TestSpec (v (some 0)) (v (some 1)) (v (some 2))
        (v (some 3)) (v none)) := by unfold TestSpec At Slice; firstOrder
  have hv : InModel M ![I,L,F,A,powers D I] := by
    intro j; fin_cases j; exact hi; exact hl; exact hf; exact ha; exact box
  have inside : test I L F A ∈ powers D I := mem_powers.mpr
    ⟨test_internal m (sub (h.sub hi)) (sub (h.sub hl))
      (sub (h.sub hf)) (sub (h.sub ha)),sep_subset⟩
  apply h.unique code _ hv (h.trans _ (h.sub box) inside)
  change ∀ x ∈ Y, x ∈ powers D I ∧ TestSpec I L F A x ↔ x = _
  intro x _
  exact ⟨fun k => (test_spec (mem_powers.mp k.1).2).mp k.2,by
    rintro rfl
    exact ⟨inside,(test_spec (mem_powers.mp inside).2).mpr rfl⟩⟩

theorem tested (v : IsMeasure D I V) :
    (∃ B ∈ V, TestSpec I L F A B) ↔ test I L F A ∈ V := by
  constructor
  · rintro ⟨B,h,k⟩
    exact (test_spec (v.parts h).2).mp k ▸ h
  · exact fun h => ⟨_,h,(test_spec (v.parts h).2).mpr rfl⟩

/-- The counterexample formula mentions neither point nor the
small-hull measure. -/
theorem Hull.all_tests (h : Hull M Y) (v : IsMeasure D I V)
    (hi : I ∈ M) (hl : L ∈ M) (hf : F ∈ M) (hu : U ∈ M) (hv : V ∈ M)
    (box : powers D I ∈ M)
    (localTests : ∀ A ∈ M, A ∈ powers D I → (A ∈ U ↔ test I L F A ∈ V)) :
    ∀ A ∈ powers D I, A ∈ U ↔ test I L F A ∈ V := by
  have p : Expressible (fun _ (w : Option (Fin 6) → Z) =>
      w none ∈ w (some 5) ∧ ¬ (w none ∈ w (some 3) ↔ ∃ B ∈ w (some 4),
        TestSpec (w (some 0)) (w (some 1)) (w (some 2)) (w none) B)) := by
    unfold TestSpec At Slice
    firstOrder
  have env : InModel M ![I,L,F,U,V,powers D I] := by
    intro j; fin_cases j; exact hi; exact hl; exact hf; exact hu; exact hv; exact box
  intro A ha
  rw [← tested v]
  by_contra bad
  obtain ⟨B,hb,c,k⟩ := h.reflect p _ env ⟨A,h.trans _ (h.sub box) ha,ha,bad⟩
  exact k ((localTests B hb c).trans (tested v).symm)

def below (I L F : Z) := I.sep (fun i => ∃ T ∈ L, pair i T ∈ F ∧ i ∈ T)

theorem concentration (ord : I.IsOrdinal) (fn : IsFunc I L F) :
    test I L F I = below I L F := by
  ext x
  by_cases hx : x ∈ I
  · obtain ⟨T,e,_⟩ := fn.2 _ hx
    have same : I ∩ x = x := by
      ext z
      rw [mem_inter]
      exact ⟨And.right,fun k => ⟨ord.mem_trans k hx,k⟩⟩
    rw [test_iff fn e,same,below,mem_sep]
    exact ⟨fun k => ⟨hx,_,(pair_mem_prod.mp (fn.1 e)).2,e,k⟩,by
      rintro ⟨_,S,_,l,t⟩
      exact (fn.2 _ hx).unique l e ▸ t⟩
  · simp only [test,below,mem_sep,hx,false_and]

theorem Ketonen.below_index (u : IsMeasure D I U) (ord : I.IsOrdinal) (k : Ketonen D I U V) :
    ∃ F ∈ D, IsFunc I (measures D I) F ∧ below I (measures D I) F ∈ V := by
  obtain ⟨F,hf,fn,ok⟩ := k
  refine ⟨F,hf,fn,?_⟩
  rw [← concentration ord fn]
  exact (ok I (u.onAlgebra u.unit)).mp u.unit

end
end UniversalDet.TA

import Comparison.Minimum

/-! A bounded countable intersection test for the set of all
measures. It is also used to reflect failure into a hull. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

theorem empty_small (m : ModelsZF D) : (∅ : Z) ∈ CountableIn D X :=
  mem_sep.mpr ⟨mem_powers.mpr ⟨m.empty,fun _ h => (notMem_empty _ h).elim⟩,
    .inl (fun ⟨_,k,_⟩ => notMem_empty _ k)⟩

theorem range_small (m : ModelsZF D) (hx : X ∈ D) {p : ℕ → Z} (hp : seqZ p ∈ D)
    (inX : ∀ n, p n ∈ X) : ZFSet.range p ∈ CountableIn D X := by
  have sub : ZFSet.range p ⊆ X := by
    intro z hz
    obtain ⟨n,rfl⟩ := mem_range.mp hz
    exact inX n
  have eq : ZFSet.range p = X.sep (fun z => ∃ i ∈ omegaZ, pair i z ∈ seqZ p) := by
    ext z
    rw [mem_sep]
    constructor
    · intro h
      refine ⟨sub h,?_⟩
      obtain ⟨n,rfl⟩ := mem_range.mp h
      exact ⟨_,natZ_in_omega n,(seqZ_apply _ _ _).mpr rfl⟩
    · rintro ⟨_,i,hi,e⟩
      obtain ⟨n,rfl⟩ := omegaZ_cases hi
      exact mem_range.mpr ⟨n,(seqZ_apply _ _ _).mp e⟩
  have code : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
  have r : ZFSet.range p ∈ D := by
    rw [eq]
    exact code.sep m hx ![omegaZ,seqZ p] (by intro i; fin_cases i; exact m.omega_mem; exact hp)
  let w : Play (Letter X) := fun n => ⟨_,inX n⟩
  apply count_of_lists m r sub
  refine ⟨_,hp,(isFunc_iff.mp (play_isFunc w)).2.1,?_⟩
  intro z hz
  obtain ⟨n,rfl⟩ := mem_range.mp hz
  exact ⟨_,natZ_in_omega n,(seqZ_apply _ _ _).mpr rfl⟩

def Meets (I C U : Z) := ∀ s ∈ C, ∃ a ∈ I, Hits U s a
def Total (D I U : Z) := ∀ A ∈ powers D I, A ∈ U ∨ I \ A ∈ U

theorem from_tests (m : ModelsZF D) (hi : I ∈ D) (hu : U ∈ D) (sub : U ⊆ powers D I)
    (dec : Total D I U) (meetTests : Meets I (traces D I) U) : IsMeasure D I U := by
  have hc : powers D I ∈ D := m.power _ hi
  have add := fun {s A : Z} (hs : s ∈ traces D I) (hA : A ∈ powers D I) =>
    adjoin_countable m hc hs hA
  have force (B : Z) (hB : B ∈ powers D I) (s : Z) (hs : s ∈ traces D I)
      (implies : ∀ a ∈ I, Hits U s a → a ∈ B) : B ∈ U := by
    refine (dec B hB).resolve_right (fun no => ?_)
    obtain ⟨a,ha,k⟩ := meetTests _ (add hs (sub no))
    exact (mem_sdiff.mp (k _ (mem_insert _ _) no)).2
      (implies a ha (fun A h => k A (mem_insert_of_mem _ h)))
  have empty : (∅ : Z) ∈ traces D I := empty_small m
  refine ⟨⟨sub,force I (mem_powers.mpr ⟨hi,fun _ h => h⟩) _ empty (fun _ h _ => h),
    ?_,?_,?_,dec,?_⟩,hu⟩
  · intro k
    obtain ⟨a,_,h⟩ := meetTests _ (add empty (sub k))
    exact notMem_empty _ (h _ (mem_insert _ _) k)
  · intro A h B hb inc
    exact force _ hb _ (add empty (sub h)) (fun _ _ k => inc (k _ (mem_insert _ _) h))
  · intro A h B k
    have a := mem_powers.mp (sub h)
    have b := mem_powers.mp (sub k)
    apply force _ (mem_powers.mpr ⟨m.intersection a.1 b.1,fun _ t => a.2 (mem_inter.mp t).1⟩)
      _ (add (add empty (sub h)) (sub k))
    intro x _ e
    exact mem_inter.mpr ⟨e _ (mem_insert_of_mem _ (mem_insert _ _)) h,e _ (mem_insert _ _) k⟩
  · intro p hp all
    have t := fun n => sub (all n)
    apply force _ (mem_powers.mpr ⟨meet_mem m hi hc hp t,sep_subset⟩) _ (range_small m hc hp t)
    exact fun _ hx k => mem_sep.mpr ⟨hx,fun n => k _ (mem_range.mpr ⟨n,rfl⟩) (all n)⟩

def Opposite (I A B : Z) :=
  (∀ z ∈ B, z ∈ I ∧ z ∉ A) ∧ ∀ z ∈ I, z ∉ A → z ∈ B

theorem opposite_iff : Opposite I A B ↔ B = I \ A := by
  constructor
  · rintro ⟨h,k⟩
    ext z
    rw [mem_sdiff]
    exact ⟨h _,fun t => k _ t.1 t.2⟩
  · rintro rfl
    exact ⟨fun _ h => mem_sdiff.mp h,fun _ a b => mem_sdiff.mpr ⟨a,b⟩⟩

def Decides (I C U : Z) := ∀ A ∈ C, A ∈ U ∨ ∃ B ∈ U, Opposite I A B

theorem decides_iff : Decides I (powers D I) U ↔ Total D I U := by
  simp only [Decides,Total,opposite_iff,exists_eq_right]

theorem measures_internal (m : ModelsZF D) (hi : I ∈ D) : measures D I ∈ D := by
  have hc : powers D I ∈ D := m.power _ hi
  have ht : traces D I ∈ D := countable_in m hc
  have p : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      Decides (v (some 0)) (v (some 1)) (v none) ∧
      Meets (v (some 0)) (v (some 2)) (v none)) := by
    unfold Decides Opposite Meets Hits
    firstOrder
  obtain ⟨φ,k⟩ := p
  have w : InModel D ![I,powers D I,traces D I] := by
    intro j; fin_cases j; exact hi; exact hc; exact ht
  apply m.chooseSubset (m.power _ hc) (show measures D I ⊆ powers D (powers D I) from sep_subset)
    _ w φ
  intro U h
  obtain ⟨hu,sub⟩ := mem_powers.mp h
  rw [measures_iff]
  refine (k _ m.trans _ _ (w.cons hu)).trans ?_
  change Decides I (powers D I) U ∧ Meets I (traces D I) U ↔ _
  rw [decides_iff]
  refine ⟨fun t => from_tests m hi hu sub t.1 t.2,fun u => ⟨u.decides,?_⟩⟩
  intro s hs
  obtain ⟨S,hS,t⟩ := u.common m hs
  obtain ⟨x,hx⟩ := u.nonempty hS
  exact ⟨x,(u.parts hS).2 hx,fun A ha k' => t A ha k' hx⟩

end
end UniversalDet.TA

import MLDiagonal

/-! Select a table of tests for all pairs of indices of a purported
    descending sequence. Choice is used only in the outside ZFC world. -/
namespace UniversalDet.MitchellChoice.Descent
noncomputable section
open ZFSet Forcing Iteration Search.Code Search.Code.Small Measure TA
variable {W I S R T F a b : Z}

def pairs : Z := filterPairs (prod omegaZ omegaZ) fun n j => n ∈ j

theorem pairs_in (m : ModelsZF W) : pairs ∈ W := by
  have c : Definable (α := Fin 1) (fun _ _ n j => n ∈ j) := by intro α f i j; firstOrder
  exact internal_pairs m (m.product m.omega_mem m.omega_mem) (@c) (v := ![∅])
    (by intro i; fin_cases i; exact m.empty)

theorem in_pairs {n j : ℕ} : pair (natZ n) (natZ j) ∈ pairs ↔ n < j := by
  rw [pairs,pair_filterPairs,pair_mem_prod,and_iff_right ⟨natZ_in_omega _,natZ_in_omega _⟩,natZ_lt]

def Need (W I C N P u F : Z) :=
  ∃ n ∈ N, ∃ j ∈ N, u = pair n j ∧ ∃ V ∈ W, ∃ U ∈ W,
    pair n V ∈ P ∧ pair j U ∈ P ∧ Works I C U V F

def options (W I P : Z) :=
  filterPairs (prod pairs (space W I)) (Need W I (powers W I) omegaZ P)

theorem options_mem (m : ModelsZF W) (hi : I ∈ W) (t : T ∈ W) : options W I T ∈ W := by
  have hx := m.power _ hi
  have e : Definable (α := Fin 4) (fun M v => Need M (v 0) (v 1) (v 2) (v 3)) := by
    intro α f u x
    unfold Need Works AtBit Slice
    firstOrder
  exact internal_pairs m (m.product (pairs_in m) (m.power _ (m.product hi hx))) (@e)
    (v := ![I,powers W I,omegaZ,T]) (by
      intro j; fin_cases j
      exact hi
      exact hx
      exact m.omega_mem
      exact t)

theorem selected (w : ModelsZFC W) (hi : I ∈ W) {p : ℕ → Z}
    (hp : seqZ p ∈ W) (meas : ∀ n, IsMeasure W I (p n))
    (q : ∀ n j : ℕ, n < j → TA.Reduces W I (p j) (p n)) :
    ∃ T ∈ W, UniqueValues T ∧ Tests W I T p := by
  have m := w.1
  have all : ∀ u ∈ pairs, ∃ F ∈ space W I, pair u F ∈ options W I (seqZ p) := by
    intro u h
    have x : u ∈ prod omegaZ omegaZ := (show pairs ⊆ prod omegaZ omegaZ from
      by unfold pairs filterPairs; exact sep_subset) h
    obtain ⟨a,y,b,z,rfl⟩ := mem_prod.mp x
    obtain ⟨n,rfl⟩ := omegaZ_cases y
    obtain ⟨j,rfl⟩ := omegaZ_cases z
    obtain ⟨F,f,k⟩ := (reduces_iff m hi (meas n)).mp (q _ _ (in_pairs.mp h))
    exact ⟨F,f,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,f⟩,_,y,_,z,rfl,_,
      (meas n).internal,_,(meas j).internal,(seqZ_apply _ _ _).mpr rfl,
      (seqZ_apply _ _ _).mpr rfl,k⟩⟩
  obtain ⟨T,t,fn,s⟩ := Omega.select w (pairs_in m) (m.power _ (m.product hi (m.power _ hi)))
    (options_mem m hi hp) all
  refine ⟨T,t,(isFunc_iff.mp fn).2.1,?_⟩
  intro n j l
  obtain ⟨F,f,_⟩ := fn.2 _ (in_pairs.mpr l)
  obtain ⟨_,i,_,k,_,e,V,_,U,_,a,b,z⟩ := pair_filterPairs.mp (s f)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain rfl := (seqZ_apply p n V).mp a
  obtain rfl := (seqZ_apply p j U).mp b
  exact ⟨F,f,z⟩

theorem no_chain (w : ModelsZFC W) (hi : I ∈ W) (o : I.IsOrdinal)
    {p : ℕ → Z} (hp : seqZ p ∈ W) (meas : ∀ n, IsMeasure W I (p n))
    (step : ∀ n, TA.Reduces W I (p (n+1)) (p n)) : False := by
  have q (n j : ℕ) (l : n < j) : TA.Reduces W I (p j) (p n) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|d
      · exact step _
      exact TA.Reduces.trans w.1 hi o (step _) (ih d)
  obtain ⟨T,t,u,v⟩ := selected w hi hp meas q
  exact impossible w.1 o hi meas t u v

theorem accessible (w : ModelsZFC W) (hi : I ∈ W) (o : I.IsOrdinal)
    (meas : ∀ U ∈ S, IsMeasure W I U)
    (step : ∀ V ∈ S, ∀ U ∈ S, pair V U ∈ R → TA.Reduces W I U V) : NoPath W S R := by
  intro p k s
  exact no_chain w hi o (p := fun n => (p n).val) k (fun n => meas _ (p n).property)
    (fun n => step _ (p n).property _ (p (n+1)).property (s n))

#print axioms accessible
end
end UniversalDet.MitchellChoice.Descent

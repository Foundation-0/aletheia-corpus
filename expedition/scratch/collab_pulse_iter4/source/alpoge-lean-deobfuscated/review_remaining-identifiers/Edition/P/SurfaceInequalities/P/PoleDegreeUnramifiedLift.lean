/- Reading edition
Relates negative valuation to non-membership, bounds pole parts by the pole degree, builds
functions with a single pole and combines these to lift each place uniquely with
ramification one.
-/

import P.SurfaceInequalities.U.UltraproductTransferInterface

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers.UnramifiedPlaceLift

open ArithmeticCore.ValuedFunctionFields
open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem principal_divisor_apply2 (L : FunctionFieldInputs) {a : F} (ha : a ≠ 0) (R : Place5 k F) : principalDivisor k a R = R.order3 a := by
  unfold principalDivisor Divisor2.ofFunctionOrZero
  split_ifs with h
  · rfl
  · exact absurd (L.finiteSupport2 k F a ha) h

theorem valuation_neg_iff_not_mem (L : FunctionFieldInputs) (R : Place5 k F) {a : F} (ha : a ≠ 0) :
    R.order3 a < 0 ↔ a ∉ R.R := by
  rw [L.hMemIff k F R a, Place5.OrderAtLeast3]
  constructor
  · rintro h (h' | h')
    · exact ha h'
    · omega
  · intro h
    by_contra h'
    exact h (Or.inr (by omega))

omit [IsCurveFunctionField k F] in
theorem pole_parts_add_le_poleDegree (D : Divisor2 k F) {R R' : Place5 k F} (h : R ≠ R') :
    max 0 (-D R) + max 0 (-D R') ≤ D.poleDegree := by
  unfold Divisor2.poleDegree
  rw [Finsupp.sum_of_support_subset D (Finset.subset_union_left (s₂ := {R, R'}))
    (fun _ n => max 0 (-n)) (fun _ _ => by simp)]
  rw [← Finset.sum_pair (f := fun x => max 0 (-D x)) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun _ _ _ => le_max_left _ _)

omit [IsCurveFunctionField k F] in
theorem pole_part_le_poleDegree (D : Divisor2 k F) (R : Place5 k F) : max 0 (-D R) ≤ D.poleDegree := by
  unfold Divisor2.poleDegree
  rw [Finsupp.sum_of_support_subset D (Finset.subset_union_left (s₂ := {R}))
    (fun _ n => max 0 (-n)) (fun _ _ => by simp)]
  rw [← Finset.sum_singleton (fun x => max 0 (-D x)) R]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun _ _ _ => le_max_left _ _)

theorem exists_pole_of_poleDegree_pos (L : FunctionFieldInputs) {a : F} (ha : a ≠ 0) (h : 0 < (principalDivisor k a).poleDegree) :
    ∃ R : Place5 k F, R.order3 a < 0 := by
  by_contra hNonzero
  push Not at hNonzero
  apply h.ne'
  unfold Divisor2.poleDegree Finsupp.sum
  refine Finset.sum_eq_zero fun R _ => ?_
  dsimp only
  rw [principal_divisor_apply2 L ha]
  have := hNonzero R
  omega

theorem exists_single_pole_of_two_genus_le (L : FunctionFieldInputs) (P : Place5 k F) (N : ℕ) (hN : 2 * (genus2 k F : ℤ) ≤ N) :
    ∃ f : F, f ≠ 0 ∧ P.order3 f = -N ∧ ∀ R, R ≠ P → R.OrderAtLeast3 0 f := by
  have hSingleWeight : Divisor2.indexWeight (Finsupp.single P (N : ℤ)) = N := by simp [Divisor2.indexWeight]
  have h1 := L.weightSpec2 k F (Finsupp.single P (N : ℤ)) P (by rw [hSingleWeight]; exact hN)
  have hnle : ¬ riemannRochSpace2 k (Finsupp.single P (N : ℤ)) ≤
      riemannRochSpace2 k (Finsupp.single P (N : ℤ) - Finsupp.single P 1) := by
    intro hle
    have := L.finiteDim k F (Finsupp.single P (N : ℤ) - Finsupp.single P 1)
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hfE, hFNotMem⟩ := SetLike.not_le_iff_exists.mp hnle
  rw [L.spaceMono] at hfE hFNotMem
  push Not at hFNotMem
  obtain ⟨R, hR⟩ := hFNotMem
  by_cases hREq9 : R = P
  · subst hREq9
    have h2 := hfE R
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at hR h2
    simp only [Place5.OrderAtLeast3, not_or] at hR h2
    have h4 := h2.resolve_left hR.1
    refine ⟨f, hR.1, by omega, fun R' hR' => ?_⟩
    have h3 := hfE R'
    simpa [Finsupp.single_apply, Ne.symm hR'] using h3
  · exfalso
    apply hR
    have h3 := hfE R
    simpa [Finsupp.single_apply, Ne.symm hREq9] using h3

theorem pole_degree_eq_of_single_pole (L : FunctionFieldInputs) {f : F} (hf : f ≠ 0) (P : Place5 k F) (N : ℕ)
    (hP : P.order3 f = -N) (hR : ∀ R, R ≠ P → R.OrderAtLeast3 0 f) : (principalDivisor k f).poleDegree = N := by
  unfold Divisor2.poleDegree Finsupp.sum
  rw [Finset.sum_eq_single P]
  · dsimp only
    rw [principal_divisor_apply2 L hf, hP]
    omega
  · intro R _ hREq9
    dsimp only
    rw [principal_divisor_apply2 L hf]
    rcases hR R hREq9 with h | h
    · exact absurd h hf
    · omega
  · intro hP'
    rw [Finsupp.notMem_support_iff.mp hP']
    simp

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers.UnramifiedPlaceLift

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers

open ArithmeticCore.ValuedFunctionFields ArithmeticCore.BogomolovMiyaokaYauTheory Filter UnramifiedPlaceLift

theorem unramified_lift_step : UnramifiedLiftStep := by
  intro L hC hD I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL P
  have : ∀ i, Nonempty (Place5 k (F i)) := fun i => by
    have := L.liftExt k (F i)
    infer_instance
  set N : ℕ := max 1 (2 * genus2 k₀ F₀)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN2 : 2 * genus2 k₀ F₀ ≤ N := le_max_right _ _
  obtain ⟨f, hFProperty, hfP, hfR⟩ := exists_single_pole_of_two_genus_le L P N (by exact_mod_cast hN2)
  have hnc : ∀ c, f ≠ algebraMap k₀ F₀ c := by
    intro c hc
    by_cases h0 : c = 0
    · exact hFProperty (by rw [hc, h0, map_zero])
    · have := L.valZero k₀ F₀ P c h0
      rw [← hc, hfP] at this
      omega
  have hDegreeFormula := (L.poleDegree k₀ F₀ f hnc).2
  rw [pole_degree_eq_of_single_pole L hFProperty P N hfP hfR] at hDegreeFormula
  have hEventuallyDegree : ∀ᶠ i in U, Φ i f ≠ 0 ∧ (principalDivisor k (Φ i f)).poleDegree = N := by
    filter_upwards [hD I U k₀ F₀ k F φ Φ hL f hnc] with i hi
    refine ⟨fun h => hi.1 0 (by rw [h, map_zero]), ?_⟩
    rw [(L.poleDegree k (F i) (Φ i f) hi.1).2, hi.2, hDegreeFormula]
  have hFNotMemRing : f ∉ P.R := (valuation_neg_iff_not_mem L P hFProperty).mp (by rw [hfP]; omega)
  have key : ∀ Q : ∀ i, Place5 k (F i), (∀ᶠ i in U, (Q i).order3 (Φ i f) < 0) →
      IsLimitPlace U Φ Q P ∧ ∀ᶠ i in U, 0 < (Q i).order3 (Φ i P.uniformizer5) ∧
        (Q i).order3 (Φ i f) = -(N : ℤ) * (Q i).order3 (Φ i P.uniformizer5) := by
    intro Q hQ
    have hnot : ∀ᶠ i in U, Φ i f ∉ (Q i).R := by
      filter_upwards [hQ, hEventuallyDegree] with i h1 h2
      exact (valuation_neg_iff_not_mem L (Q i) h2.1).mp h1
    have hT : IsLimitPlace U Φ Q P := by
      rcases (hC I U k₀ F₀ k F φ Φ hL Q).1 with hAll10 | ⟨P', hP'⟩
      · obtain ⟨i, h1, h2⟩ := ((hAll10 f).and hnot).exists
        exact absurd h1 h2
      · have hPointEq : P' = P := by
          by_contra hNonzero
          have hm : f ∈ P'.R := (L.hMemIff k₀ F₀ P' f).mpr (hfR P' hNonzero)
          obtain ⟨i, h1, h2⟩ := (((hP' f).mp hm).and hnot).exists
          exact absurd h1 h2
        exact hPointEq ▸ hP'
    refine ⟨hT, ?_⟩
    filter_upwards [(hC I U k₀ F₀ k F φ Φ hL Q).2 P hT f] with i hi
    exact ⟨hi.1, by rw [hi.2.1, hfP]⟩
  have hEventuallyPole : ∀ᶠ i in U, ∀ R : Place5 k (F i), R.order3 (Φ i f) < 0 →
      0 < R.order3 (Φ i P.uniformizer5) ∧ R.order3 (Φ i f) = -(N : ℤ) * R.order3 (Φ i P.uniformizer5) := by
    refine eventually_forall_of_forall_choice U (fun i (R : Place5 k (F i)) => R.order3 (Φ i f) < 0 →
      0 < R.order3 (Φ i P.uniformizer5) ∧ R.order3 (Φ i f) = -(N : ℤ) * R.order3 (Φ i P.uniformizer5)) fun Q' => ?_
    by_cases h : ∀ᶠ i in U, (Q' i).order3 (Φ i f) < 0
    · filter_upwards [(key Q' h).2] with i hi _
      exact hi
    · filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi hneg
      exact absurd hneg hi
  let Q : ∀ i, Place5 k (F i) := fun i => Classical.epsilon fun R : Place5 k (F i) => R.order3 (Φ i f) < 0
  have hQ : ∀ᶠ i in U, (Q i).order3 (Φ i f) < 0 := by
    filter_upwards [hEventuallyDegree] with i hi
    exact Classical.epsilon_spec (exists_pole_of_poleDegree_pos L hi.1 (by rw [hi.2]; omega))
  have hfin : ∀ᶠ i in U, (Q i).order3 (Φ i P.uniformizer5) = 1 ∧
      ∀ R : Place5 k (F i), R.order3 (Φ i f) < 0 → R = Q i := by
    filter_upwards [hQ, hEventuallyPole, hEventuallyDegree] with i hq ha hp
    obtain ⟨e1, he1⟩ := ha (Q i) hq
    have hle := pole_part_le_poleDegree (principalDivisor k (Φ i f)) (Q i)
    rw [principal_divisor_apply2 L hp.1, hp.2, he1] at hle
    have hle' := (le_max_right _ _).trans hle
    refine ⟨by nlinarith, fun R hR => ?_⟩
    by_contra hNonzero
    obtain ⟨e2, hOrderSpec⟩ := ha R hR
    have h2 := pole_parts_add_le_poleDegree (principalDivisor k (Φ i f)) hNonzero
    rw [principal_divisor_apply2 L hp.1, principal_divisor_apply2 L hp.1, hp.2, he1, hOrderSpec] at h2
    have h3 := (add_le_add (le_max_right _ _) (le_max_right _ _)).trans h2
    nlinarith
  refine ⟨Q, (key Q hQ).1, hfin.mono fun i hi => hi.1, fun Q' hT' => ?_⟩
  have hnot : ∀ᶠ i in U, Φ i f ∉ (Q' i).R :=
    Ultrafilter.eventually_not.mpr fun h => hFNotMemRing ((hT' f).mpr h)
  filter_upwards [hnot, hfin, hEventuallyDegree] with i h1 h2 h3
  exact h2.2 _ ((valuation_neg_iff_not_mem L (Q' i) h3.1).mpr h1)

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers

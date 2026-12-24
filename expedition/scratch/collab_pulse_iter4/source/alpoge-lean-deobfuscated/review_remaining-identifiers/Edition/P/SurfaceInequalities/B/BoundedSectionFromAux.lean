/- Reading edition
Uses the bounded-slope input with a bound hypothesis and an auxiliary estimate to
establish a conditional property of sections attached to the local data.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem bounded_section_of_aux : SectionPairExistenceOfInputs := by
  intro T hA2 hW hRoots L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS E hE
  have hC := T.point_bound_inputs.saturated_of_lift_base
  have hP := hM.pre
  have sk := T.loc.skel L S
  have hForm := T.point_bound_inputs.form.realize L Ω F t hB X b S M hP
  have hBApp := (hA2 L Ω F t hB X b S M hP 15).1
  have wr := (hW L Ω F t hB X b S M hP).1
  have en : ∀ {β}, β ∈ S.positiveDegreeBranches ↔ β ∈ S.nodeSupport2 ∧ 0 < S.d β.1 := Finset.mem_filter
  have hValNeZero7 : ∀ (γ : S.ComponentPlace) (y : S.K γ.1), y ≠ 0 → γ.2.order3 y = 0 → γ.2.val y ≠ 0 := fun γ y h0 h =>
    (γ.2.val_ne_zero_iff2 hC h0 ((γ.2.upperTail_iff_of_ne_zero h0).mpr h.ge)).mpr h
  have key : ∀ q ∈ gaussSupNormUnitBall X b.1 15, ∀ γ : S.ComponentPlace, ∃ u : S.K γ.1, u ≠ 0 ∧ γ.2.order3 u = 0 ∧
      sectionReduction X M 15 γ q = M.reduceQuotientByDerivPow X ((15 : ℕ) : ℤ) q γ.1 * S.gen γ ^ ((15 : ℕ) : ℤ) * u := by
    intro q hq γ
    obtain ⟨u, u0, u1, -, hu⟩ := (hForm γ ((15 : ℕ) : ℤ) q).2.2.2
    have e1 := (hForm γ ((15 : ℕ) : ℤ) q).1
    rw [zpow_natCast] at e1 hu
    exact ⟨u, u0, u1, hu (e1 ▸ ((hBApp q).mp hq γ).2.1)⟩
  have hGeneratorNeZero : ∀ q ∈ gaussSupNormUnitBall X b.1 15, ∀ γ : S.ComponentPlace, sectionReduction X M 15 γ q ≠ 0 → M.reduceQuotientByDerivPow X ((15 : ℕ) : ℤ) q γ.1 ≠ 0 := by
    intro q hq γ h h0
    obtain ⟨u, -, -, e⟩ := key q hq γ
    exact h (by rw [e, h0, zero_mul, zero_mul])
  let pt : S.ι → S.ComponentPlace := fun i => ⟨i, (S.infinite_unbranched_places hC.liftExt i).nonempty.some⟩
  have proportional_tensor_left : ∀ i, pt i ∉ S.nodeSupport2 := fun i => (S.infinite_unbranched_places hC.liftExt i).nonempty.some_mem
  let Z₁ : Finset S.ComponentPlace := S.positiveDegreeBranches ∪ (Finset.univ.filter fun i => 0 < S.d i).image pt
  have pt₁ : ∀ i, 0 < S.d i → pt i ∈ Z₁ := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem pt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  have hDegPos2 : ∀ γ ∈ Z₁, 0 < S.d γ.1 := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · exact (en.mp h).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
  obtain ⟨s, hs, hs1, -⟩ := hRoots L Ω F t hB hg X b S M hM hS Z₁ hDegPos2
  have hWr := (wr s hs).1
  have hGeneratorAtPos : ∀ i, 0 < S.d i → M.reduceQuotientByDerivPow X ((15 : ℕ) : ℤ) s i ≠ 0 := fun i hi =>
    hGeneratorNeZero s hWr (pt i) (hs1 (pt i) (pt₁ i hi)).1
  let A : ∀ i, Set (Place5 L (S.K i)) := fun i =>
    {P | 0 < S.d i ∧ (P.order3 (M.reduceQuotientByDerivPow X ((15 : ℕ) : ℤ) s i) ≠ 0 ∨ ((S.X i).K + S.indicatorDivisor i) P ≠ 0)}
  have hA : ∀ i, (A i).Finite := by
    intro i
    by_cases hi : 0 < S.d i
    · refine ((hC.finiteSupport2 L (S.K i) _ (hGeneratorAtPos i hi)).union
        ((S.X i).K + S.indicatorDivisor i).support.finite_toSet).subset ?_
      rintro P ⟨-, h | h⟩
      · exact Or.inl h
      · exact Or.inr (Finsupp.mem_support_iff.mpr h)
    · exact Set.finite_empty.subset fun P hP => hi hP.1
  let badSet : Set S.ComponentPlace := {γ | γ ∉ S.nodeSupport2 ∧ 0 < S.d γ.1 ∧ γ.2.val (sectionReduction X M 15 γ s) = 0}
  have hFinite : badSet.Finite := by
    refine (Set.finite_iUnion fun i => (hA i).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨-, hd, hEval⟩
    refine Set.mem_iUnion.mpr ⟨i, P, ⟨hd, ?_⟩, rfl⟩
    by_contra hc
    push Not at hc
    obtain ⟨u, u0, u1, e⟩ := key s hWr ⟨i, P⟩
    obtain ⟨hSk, g1⟩ := sk.2.2.1 ⟨i, P⟩
    have hGenNe := hGeneratorAtPos i hd
    have h2 : (S.X i).K P + S.indicatorDivisor i P = 0 := by simpa using hc.2
    have m0 : M.reduceQuotientByDerivPow X ((15 : ℕ) : ℤ) s i * S.gen ⟨i, P⟩ ^ ((15 : ℕ) : ℤ) ≠ 0 :=
      mul_ne_zero hGenNe (zpow_ne_zero _ hSk)
    refine hValNeZero7 ⟨i, P⟩ _ ?_ ?_ hEval
    · rw [e]
      exact mul_ne_zero m0 u0
    · rw [e, hC.existence3 _ _ P _ _ m0 u0, hC.existence3 _ _ P _ _ hGenNe (zpow_ne_zero _ hSk),
        P.order_zpow2 hC.existence3 hSk]
      simp only at g1
      rw [g1, h2, u1, hc.1]
      simp
  let Z₂ : Finset S.ComponentPlace := (S.positiveDegreeBranches \ E) ∪ hFinite.toFinset
  have hDegPos : ∀ γ ∈ Z₂, 0 < S.d γ.1 := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · exact (en.mp (Finset.mem_sdiff.mp h).1).2
    · exact ((hFinite.mem_toFinset).mp h).2.1
  obtain ⟨r, hr, hr1, hRootProp⟩ := hRoots L Ω F t hB hg X b S M hM hS Z₂ hDegPos
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < S.d i := by
    by_contra h
    push Not at h
    have h1 := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    rw [T.loc.degree L Ω F t hB X b S M hP] at h1
    omega
  have s0 : s ≠ 0 := by
    rintro rfl
    apply (hs1 (pt i₀) (pt₁ i₀ hi₀)).1
    simp only [sectionReduction, zero_mul]
    exact hM.toIsReductionModel.reduce_zero5 _
  have hNormOne : ∀ β ∈ S.positiveDegreeBranches, ∀ y : S.K β.1, HasPrescribedBranchOrder β y → β.2.order3 y = 1 := fun β hβ y h => by
    simpa [(en.mp hβ).1] using h.2
  refine ⟨s, hs, r, hr, ⟨⟨hWr, (wr r hr).1, s0⟩, fun β hβ => ⟨(wr s hs).2 β hβ, (wr r hr).2 β hβ⟩,
    fun β hβ => ⟨?_, ?_⟩, fun β hβ hn2 => ⟨?_, ?_⟩, fun β hn hd => ?_⟩⟩
  · exact hNormOne β (hE hβ) _ (hs1 β (Finset.mem_union_left _ (hE hβ)))
  · refine hRootProp β (en.mp (hE hβ)).1 fun h => ?_
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_sdiff.mp h).2 hβ
    · exact ((hFinite.mem_toFinset).mp h).1 (en.mp (hE hβ)).1
  · exact hNormOne β hβ _ (hs1 β (Finset.mem_union_left _ hβ))
  · exact hNormOne β hβ _ (hr1 β (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hβ, hn2⟩)))
  · by_cases hEval : β.2.val (sectionReduction X M 15 β s) = 0
    · right
      have h := hr1 β (Finset.mem_union_right _ ((hFinite.mem_toFinset).mpr ⟨hn, hd, hEval⟩))
      exact hValNeZero7 β _ h.1 (by simpa [hn] using h.2)
    · exact Or.inl hEval

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

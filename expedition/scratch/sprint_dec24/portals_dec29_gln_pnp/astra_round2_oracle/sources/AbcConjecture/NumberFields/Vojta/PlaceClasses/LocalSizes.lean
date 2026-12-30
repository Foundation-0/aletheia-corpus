module
public import AbcConjecture.NumberFields.Vojta.PlaceClasses.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Types
open NumberField Height

theorem posLog_finitePlace_support_finite {F : Type} [Field F] [NumberField F] (x : F) :
    (Function.support fun w : FinitePlace F => Real.posLog (w x)).Finite := by
  by_cases hx : x = 0
  · simp [hx]
  · refine Set.Finite.subset (s := Function.mulSupport fun w : FinitePlace F => w x)
      (FinitePlace.hasFiniteMulSupport hx) fun w hw => ?_
    rw [Function.mem_support] at hw
    rw [Function.mem_mulSupport]
    intro h1
    exact hw (by rw [h1, Real.posLog_one])

theorem posLog_le_sum_posLog {Φ : Type} [Fintype Φ] (r : Φ → ℝ) (f : Φ) :
    Real.posLog (r f) ≤ ∑ g, Real.posLog (r g) :=
  Finset.single_le_sum (fun _ _ => Real.posLog_nonneg) (Finset.mem_univ f)

theorem localSizes : LocalSizes := by
  intro F _ _ Φ _ v a b
  classical
  have hfin : ∀ f, (Function.support fun w : FinitePlace F => Real.posLog (w (v f))).Finite :=
    fun f => posLog_finitePlace_support_finite (v f)
  have hTfin : (⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f))).Finite :=
    Set.finite_iUnion hfin
  have hsub : (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))) ⊆
      ⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f)) :=
    fun w hw => Set.mem_iUnion.2 ⟨b w, hw⟩
  have hs : (⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f))) ⊆
      (hTfin.toFinset : Set (FinitePlace F)) := by
    rw [Set.Finite.coe_toFinset]
  refine ⟨hTfin.subset hsub, ?_⟩
  have hh : ∀ f, logHeight₁ (v f) = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v f)) +
      ∑ w ∈ hTfin.toFinset, Real.posLog (w (v f)) := by
    intro f
    rw [NumberField.logHeight₁_eq, finsum_eq_finsetSum_of_support_subset _
      ((Set.subset_iUnion (fun f => Function.support fun w : FinitePlace F => Real.posLog (w (v f))) f).trans hs)]
  rw [finsum_eq_finsetSum_of_support_subset _ (hsub.trans hs), Finset.sum_congr rfl fun f _ => hh f,
    Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (posLog_le_sum_posLog (fun g => w (v g)) (a w)) (Nat.cast_nonneg _)
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => posLog_le_sum_posLog (fun g => w (v g)) (b w)

end AbcNumberFields.V.Types
